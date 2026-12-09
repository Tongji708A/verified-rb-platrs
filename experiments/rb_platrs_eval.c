/*
 * rb_platrs_eval.c -- Preliminary C11 Evaluation Harness for PLATRS
 * (arXiv:2611.30453v1, JackAugust/PLATRS) and Candidate Repair RB-PLATRS.
 *
 * Links directly against the unmodified official JackAugust/PLATRS C11 arithmetic
 * and protocol modules (params.c, poly.c, ntt.c, xof.c, distributions.c,
 * hash_utils.c, mlwe.c, zk_proof.c, platrs.c, commit.c, transcript.c, sel.c,
 * lin2.c, platrs2.c) under Set-III (d=256, q=8380417, k=5, l=6, eta=3, omega=20).
 *
 * Scope notes:
 *  - ATK-2, ATK-3, and ATK-4a execute directly against unmodified official PLATRS
 *    functions (platrs2_sign, platrs2_verify_at, platrs2_verify, platrs2_link,
 *    platrs2_open, platrs2_judge, sel_rowsum_ok, sel_open).
 *  - Because platrs2_verify() in the official repository explicitly returns
 *    PLATRS2_ENOBIND (-4) (documented in include/platrs2.h) and omits u_hat,
 *    ATK-1b and ATK-4b evaluate our local C11 model of Paper Algorithms 1 and 2.
 *  - ATK-5 evaluates exact CRT-NTT cyclotomic ring inversion in R_q to test the
 *    norm bound stated in Appendix B-G Proposition 22 (arXiv:2611.30453v1).
 */
#include "params.h"
#include "poly.h"
#include "ntt.h"
#include "xof.h"
#include "distributions.h"
#include "mlwe.h"
#include "commit.h"
#include "transcript.h"
#include "sel.h"
#include "lin2.h"
#include "platrs.h"
#include "platrs2.h"

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
__declspec(dllimport) int __stdcall QueryPerformanceCounter(int64_t *lpPerformanceCount);
__declspec(dllimport) int __stdcall QueryPerformanceFrequency(int64_t *lpFrequency);
static double wall_ms(void) {
    static int64_t freq = 0;
    if (freq == 0) QueryPerformanceFrequency(&freq);
    int64_t c = 0;
    QueryPerformanceCounter(&c);
    return 1000.0 * (double)c / (double)freq;
}
#else
#include <time.h>
static double wall_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return 1000.0 * (double)ts.tv_sec + 1e-6 * (double)ts.tv_nsec;
}
#endif

/* =========================================================================
 * Helpers for modular arithmetic & statistics
 * ========================================================================= */

static int64_t mod_pow64(int64_t b, int64_t e, int64_t m) {
    int64_t r = 1;
    b %= m;
    if (b < 0) b += m;
    while (e > 0) {
        if (e & 1) r = (r * b) % m;
        b = (b * b) % m;
        e >>= 1;
    }
    return r;
}

/* Check whether c is an invertible unit in R_q = Z_q[X]/(X^d + 1) via full CRT NTT. */
static int poly_is_unit_ntt(const poly_t *c, int d) {
    poly_t tmp = *c;
    ntt_forward(&tmp, d);
    for (int i = 0; i < d; i++) {
        if (tmp.c[i] == 0) return 0;
    }
    return 1;
}

/* Exact inverse in R_q via NTT slotwise inversion; returns 1 if unit, 0 if zero-divisor. */
static int poly_inv_ntt(poly_t *inv_out, const poly_t *c, int d, int64_t q) {
    poly_t tmp = *c;
    ntt_forward(&tmp, d);
    for (int i = 0; i < d; i++) {
        if (tmp.c[i] == 0) return 0;
        tmp.c[i] = mod_pow64(tmp.c[i], q - 2, q);
    }
    ntt_inverse(&tmp, d);
    *inv_out = tmp;
    return 1;
}

static void compute_stats(const double *arr, int n, double *mean, double *sd, double *med) {
    double s = 0.0;
    for (int i = 0; i < n; i++) s += arr[i];
    double m = s / (double)n;
    double v = 0.0;
    for (int i = 0; i < n; i++) {
        double d = arr[i] - m;
        v += d * d;
    }
    *mean = m;
    *sd = (n > 1) ? sqrt(v / (double)(n - 1)) : 0.0;
    double *cp = (double *)malloc((size_t)n * sizeof(double));
    for (int i = 0; i < n; i++) cp[i] = arr[i];
    for (int i = 0; i < n - 1; i++)
        for (int j = i + 1; j < n; j++)
            if (cp[j] < cp[i]) { double t = cp[i]; cp[i] = cp[j]; cp[j] = t; }
    *med = (n & 1) ? cp[n / 2] : 0.5 * (cp[n / 2 - 1] + cp[n / 2]);
    free(cp);
}

/* Replicate platrs2.c helpers needed to test paper Algorithm 2 & framing witness */
static void hash_ev_mat(mat_kl_t *M, const char *dom, const char *event,
                        int k, int l, int d, int64_t q) {
    size_t el = strlen(event), dl = strlen(dom);
    uint8_t *buf = (uint8_t *)malloc(dl + 1 + el);
    uint8_t seed[32];
    memcpy(buf, dom, dl);
    buf[dl] = 0;
    memcpy(buf + dl + 1, event, el);
    platrs_shake256(seed, sizeof seed, buf, dl + 1 + el);
    free(buf);
    rng_t rng;
    rng_seed(&rng, seed, sizeof seed);
    for (int i = 0; i < k; i++)
        for (int j = 0; j < l; j++)
            sample_uniform_range(&M->m[i][j], 1, d, q - 1, q, &rng);
}

static void keyed_etag(poly_t *etag, int k, const poly_t *s2, int l,
                       const char *event, int d, int64_t q, int eta) {
    size_t nb = (size_t)l * (size_t)d * 3, el = strlen(event);
    const char *dom = "PLATRS2/H2/tag";
    uint8_t *buf = (uint8_t *)malloc(nb + el + 32);
    size_t p = strlen(dom);
    memcpy(buf, dom, p);
    buf[p++] = 0;
    for (int i = 0; i < l; i++)
        for (int c = 0; c < d; c++) {
            uint32_t v = (uint32_t)s2[i].c[c];
            buf[p++] = (uint8_t)(v & 0xFF);
            buf[p++] = (uint8_t)((v >> 8) & 0xFF);
            buf[p++] = (uint8_t)((v >> 16) & 0xFF);
        }
    memcpy(buf + p, event, el);
    p += el;
    uint8_t seed[32];
    platrs_shake256(seed, sizeof seed, buf, p);
    free(buf);
    rng_t rng;
    rng_seed(&rng, seed, sizeof seed);
    sample_chi(etag, k, d, eta, q, &rng);
}

static void split_enc(poly_t *t, poly_t *et, const vec_l_t *enc, int l,
                      int d, int64_t q, int64_t p) {
    for (int i = 0; i < l; i++)
        for (int c = 0; c < d; c++) {
            int64_t v = enc->v[i].c[c];
            int64_t ti = v / p, rem = v % p;
            if (rem > p / 2) { ti += 1; rem -= p; }
            else if (rem < -(p / 2)) { ti -= 1; rem += p; }
            int64_t tr = ti % q; if (tr < 0) tr += q;
            int64_t er = rem % q; if (er < 0) er += q;
            t[i].c[c] = tr;
            et[i].c[c] = er;
        }
}

static int sparse_chal_platrs(poly_t *c, transcript_t *tr, int d, int64_t q, int omega) {
    uint8_t *buf = (uint8_t *)malloc((size_t)2 * (size_t)omega);
    if (!buf) return 0;
    if (!tr_challenge(tr, buf, (size_t)2 * (size_t)omega)) { free(buf); return 0; }
    poly_zero(c, d);
    for (int i = 0; i < omega; i++) {
        int idx = (int)(((unsigned)buf[2 * i]) % (unsigned)d);
        c->c[idx] = (buf[2 * i + 1] & 1) ? 1 : (q - 1);
    }
    free(buf);
    return 1;
}

/* =========================================================================
 * Paper Algorithm 1 & 2 Absorbed-Commitment Model (Section V-C, Eq. (8), Alg. 2)
 * Demonstrates that even when u_hat = encode(P1, P2) + H * rho is implemented
 * exactly as written in Algorithm 2, ring R is never algebraically bound to u_hat,
 * so any outsider (pk_out not in R) passes Algorithm 2 Verify = 1 with Pr = 1.00!
 * ========================================================================= */
#define ALG2_MH 11   /* k + l = 11 columns for H in R_q^{2k x m_H} */

typedef struct {
    commit_mat_t H;           /* 2k x ALG2_MH */
    poly_t u_hat[2 * PLATRS_K_MAX];
    poly_t T_u1[PLATRS_K_MAX], T_u2[PLATRS_K_MAX], T_tag[PLATRS_K_MAX];
    poly_t T_c1[PLATRS_L_MAX], T_c2[PLATRS_L_MAX];
    poly_t z_s1[PLATRS_L_MAX], z_e1[PLATRS_K_MAX];
    poly_t z_s2[PLATRS_L_MAX], z_e2[PLATRS_K_MAX];
    poly_t z_etag[PLATRS_K_MAX];
    poly_t z_r[PLATRS_K_MAX], z_e3[PLATRS_L_MAX], z_e4[PLATRS_L_MAX];
    poly_t z_rho[ALG2_MH];
    vec_k_t tau;
    vec_l_t c1, c2;
    sel_proof_t sel_pf;
} alg2_sig_t;

static void init_any_mat(commit_mat_t *A, int rows, int cols, int d, int64_t q,
                         const uint8_t *seed, size_t seedlen) {
    A->rows = rows; A->cols = cols; A->d = d; A->q = q;
    A->m = (poly_t *)malloc((size_t)rows * (size_t)cols * sizeof(poly_t));
    uint8_t xseed[32];
    platrs_shake256(xseed, 32, seed, seedlen);
    rng_t r;
    rng_seed(&r, xseed, 32);
    for (int i = 0; i < rows * cols; i++)
        sample_uniform_range(&A->m[i], 1, d, q - 1, q, &r);
}

static void commit_mat_to_ntt_copy(commit_mat_t *dst, const commit_mat_t *src);
static void commit_eval_ntt_fast(poly_t *out, const commit_mat_t *M_ntt, const poly_t *x, int d);

static int alg2_outsider_forge_and_verify(const platrs_pp_t *pp, const platrs_params_t *pr,
                                          const platrs_pk_t *ring, int N,
                                          platrs2_ctx_t *p2ctx, rng_t *rng,
                                          int *judge_acquitted) {
    const int k = pr->k, l = pr->l, d = pr->d;
    const int64_t q = pr->q;

    /* Outsider generates a fresh lattice keypair NOT in ring R! */
    platrs_pk_t pk_out;
    platrs_sk_t sk_out;
    platrs_keygen(&pk_out, &sk_out, pp, rng);

    commit_mat_t H, H_ntt;
    uint8_t hseed[32];
    platrs_shake256(hseed, 32, (const uint8_t *)"PLATRS/ALG2/H", 13);
    init_any_mat(&H, 2 * k, ALG2_MH, d, q, hseed, 32);
    commit_mat_to_ntt_copy(&H_ntt, &H);

    poly_t rho[ALG2_MH], Hrho[2 * PLATRS_K_MAX], u_hat[2 * PLATRS_K_MAX];
    sample_uniform_small(rho, ALG2_MH, d, pr->eta, q, rng);
    commit_eval_ntt_fast(Hrho, &H_ntt, rho, d);
    for (int i = 0; i < k; i++) {
        poly_add(&u_hat[i], &pk_out.P1.v[i], &Hrho[i], d, q);
        poly_add(&u_hat[k + i], &pk_out.P2.v[i], &Hrho[k + i], d, q);
    }

    const char *msg = "endorse-clinical-cohort-tx";
    const char *ev  = "event-2026-batch-01";
    mat_kl_t Aev;
    hash_ev_mat(&Aev, "PLATRS2/H1/event", ev, k, l, d, q);

    poly_t etag[PLATRS_K_MAX], r_enc[PLATRS_K_MAX], e3[PLATRS_L_MAX], e4[PLATRS_L_MAX];
    keyed_etag(etag, k, sk_out.s2.v, l, ev, d, q, pr->eta);
    vec_k_t tau;
    mat_kl_mul_vec_l(&tau, &Aev, &sk_out.s2, k, l, d, q);
    vec_add(tau.v, tau.v, etag, k, d, q);

    sample_uniform_small(r_enc, k, d, pr->eta, q, rng);
    sample_chi(e3, l, d, pr->eta, q, rng);
    sample_chi(e4, l, d, pr->eta, q, rng);
    vec_l_t c1, c2, enc;
    mat_kl_transpose_mul(&c1, &pp->B, (const vec_k_t *)r_enc, k, l, d, q);
    vec_add(c1.v, c1.v, e3, l, d, q);
    mat_kl_transpose_mul(&c2, &pp->P_TA, (const vec_k_t *)r_enc, k, l, d, q);
    vec_add(c2.v, c2.v, e4, l, d, q);
    mlwe_encode(&enc, &pk_out.P2, pr);
    vec_add(c2.v, c2.v, enc.v, l, d, q);

    /* Absorbed witness masks (2^20 - 1 for fast ~2-pass rejection) */
    int64_t Bmask = 1048575;
    poly_t y_s1[PLATRS_L_MAX], y_e1[PLATRS_K_MAX], y_s2[PLATRS_L_MAX], y_e2[PLATRS_K_MAX];
    poly_t y_etag[PLATRS_K_MAX], y_r[PLATRS_K_MAX], y_e3[PLATRS_L_MAX], y_e4[PLATRS_L_MAX];
    poly_t y_rho[ALG2_MH], Hy_rho[2 * PLATRS_K_MAX];
    poly_t T_u1[PLATRS_K_MAX], T_u2[PLATRS_K_MAX], T_tag[PLATRS_K_MAX];
    poly_t T_c1[PLATRS_L_MAX], T_c2[PLATRS_L_MAX];
    poly_t z_s1[PLATRS_L_MAX], z_e1[PLATRS_K_MAX], z_s2[PLATRS_L_MAX], z_e2[PLATRS_K_MAX];
    poly_t z_etag[PLATRS_K_MAX], z_r[PLATRS_K_MAX], z_e3[PLATRS_L_MAX], z_e4[PLATRS_L_MAX];
    poly_t z_rho[ALG2_MH];

    sel_witness_t *ws = (sel_witness_t *)calloc(1, sizeof(sel_witness_t));
    sel_proof_t *spf = (sel_proof_t *)calloc(1, sizeof(sel_proof_t));
    int digits[SEL_KAPPA_MAX] = {0};
    sel_digits(0, p2ctx->kappa, p2ctx->beta, digits);

    poly_t ch, xx;
    int signed_ok = 0;
    for (int att = 0; att < 128 && !signed_ok; att++) {
        sample_uniform_range(y_s1, l, d, Bmask, q, rng);
        sample_uniform_range(y_e1, k, d, Bmask, q, rng);
        sample_uniform_range(y_s2, l, d, Bmask, q, rng);
        sample_uniform_range(y_e2, k, d, Bmask, q, rng);
        sample_uniform_range(y_etag, k, d, Bmask, q, rng);
        sample_uniform_range(y_r, k, d, Bmask, q, rng);
        sample_uniform_range(y_e3, l, d, Bmask, q, rng);
        sample_uniform_range(y_e4, l, d, Bmask, q, rng);
        sample_uniform_range(y_rho, ALG2_MH, d, Bmask, q, rng);

        commit_eval_ntt_fast(Hy_rho, &H_ntt, y_rho, d);
        vec_k_t kv, kv2;
        vec_l_t lv;
        mat_kl_mul_vec_l(&kv, &pp->A, (const vec_l_t *)y_s1, k, l, d, q);
        vec_add(kv.v, kv.v, y_e1, k, d, q);
        vec_add(T_u1, kv.v, Hy_rho, k, d, q);

        mat_kl_mul_vec_l(&kv2, &pp->B, (const vec_l_t *)y_s2, k, l, d, q);
        vec_add(kv2.v, kv2.v, y_e2, k, d, q);
        vec_add(T_u2, kv2.v, Hy_rho + k, k, d, q);

        mat_kl_mul_vec_l(&kv, &Aev, (const vec_l_t *)y_s2, k, l, d, q);
        vec_add(T_tag, kv.v, y_etag, k, d, q);

        mat_kl_transpose_mul(&lv, &pp->B, (const vec_k_t *)y_r, k, l, d, q);
        vec_add(T_c1, lv.v, y_e3, l, d, q);

        mat_kl_transpose_mul(&lv, &pp->P_TA, (const vec_k_t *)y_r, k, l, d, q);
        vec_add(T_c2, lv.v, y_e4, l, d, q);
        vec_l_t enc_y2;
        mlwe_encode(&enc_y2, &kv2, pr);
        vec_add(T_c2, T_c2, enc_y2.v, l, d, q);

        sel_commit(&p2ctx->sel, ws, digits, rng);

        /* Absorb public ring R, msg, event, u_hat, tau, c1, c2, T, B_hi into H3 */
        transcript_t tr;
        tr_init(&tr, "PLATRS/ALG2");
        tr_absorb(&tr, msg, strlen(msg));
        tr_absorb(&tr, ev, strlen(ev));
        for (int i = 0; i < N; i++) tr_absorb_poly(&tr, &ring[i].P1.v[0], d, q);
        for (int i = 0; i < 2 * k; i++) tr_absorb_poly(&tr, &u_hat[i], d, q);
        for (int i = 0; i < k; i++) tr_absorb_poly(&tr, &tau.v[i], d, q);
        for (int i = 0; i < l; i++) { tr_absorb_poly(&tr, &c1.v[i], d, q); tr_absorb_poly(&tr, &c2.v[i], d, q); }
        for (int i = 0; i < k; i++) {
            tr_absorb_poly(&tr, &T_u1[i], d, q);
            tr_absorb_poly(&tr, &T_u2[i], d, q);
            tr_absorb_poly(&tr, &T_tag[i], d, q);
        }
        for (int i = 0; i < l; i++) {
            tr_absorb_poly(&tr, &T_c1[i], d, q);
            tr_absorb_poly(&tr, &T_c2[i], d, q);
        }
        sel_absorb(&tr, &p2ctx->sel, ws);
        sparse_chal_platrs(&ch, &tr, d, q, pr->omega);
        tr_challenge_poly(&tr, &xx, d, q, 1);

        poly_t tmp;
        int rej = 0;
        int64_t Bacc = Bmask - pr->omega * pr->eta;
        #define RESP_VEC(zarr, yarr, warr, len) \
            for (int ii = 0; ii < (len); ii++) { \
                poly_mul(&tmp, &ch, &(warr)[ii], d, q); \
                poly_add(&(zarr)[ii], &(yarr)[ii], &tmp, d, q); \
                if (poly_norm_inf(&(zarr)[ii], d, q) > Bacc) rej = 1; \
            }
        RESP_VEC(z_s1, y_s1, sk_out.s1.v, l);
        RESP_VEC(z_e1, y_e1, sk_out.e1.v, k);
        RESP_VEC(z_s2, y_s2, sk_out.s2.v, l);
        RESP_VEC(z_e2, y_e2, sk_out.e2.v, k);
        RESP_VEC(z_etag, y_etag, etag, k);
        RESP_VEC(z_r, y_r, r_enc, k);
        RESP_VEC(z_e3, y_e3, e3, l);
        RESP_VEC(z_e4, y_e4, e4, l);
        RESP_VEC(z_rho, y_rho, rho, ALG2_MH);
        #undef RESP_VEC
        if (rej) continue;
        sel_respond(spf, &p2ctx->sel, ws, &xx);
        signed_ok = 1;
    }

    /* Now run Paper Algorithm 2 Public Index-Free Verify(pp, M, event, R, sigma)! */
    int ver_ok = signed_ok;
    if (ver_ok) {
        transcript_t trv;
        tr_init(&trv, "PLATRS/ALG2");
        tr_absorb(&trv, msg, strlen(msg));
        tr_absorb(&trv, ev, strlen(ev));
        for (int i = 0; i < N; i++) tr_absorb_poly(&trv, &ring[i].P1.v[0], d, q);
        for (int i = 0; i < 2 * k; i++) tr_absorb_poly(&trv, &u_hat[i], d, q);
        for (int i = 0; i < k; i++) tr_absorb_poly(&trv, &tau.v[i], d, q);
        for (int i = 0; i < l; i++) { tr_absorb_poly(&trv, &c1.v[i], d, q); tr_absorb_poly(&trv, &c2.v[i], d, q); }
        for (int i = 0; i < k; i++) {
            tr_absorb_poly(&trv, &T_u1[i], d, q);
            tr_absorb_poly(&trv, &T_u2[i], d, q);
            tr_absorb_poly(&trv, &T_tag[i], d, q);
        }
        for (int i = 0; i < l; i++) {
            tr_absorb_poly(&trv, &T_c1[i], d, q);
            tr_absorb_poly(&trv, &T_c2[i], d, q);
        }
        for (int i = 0; i < p2ctx->sel.nhat; i++) tr_absorb_poly(&trv, &spf->B_hi[i], d, q);
        poly_t ch_v, xx_v;
        sparse_chal_platrs(&ch_v, &trv, d, q, pr->omega);
        tr_challenge_poly(&trv, &xx_v, d, q, 1);

        if (!sel_rowsum_ok(&p2ctx->sel, spf, &xx_v)) ver_ok = 0;
        if (!sel_open(&p2ctx->sel, spf, &xx_v, (int64_t)1 << (p2ctx->sel.KA - 1), NULL)) ver_ok = 0;

        /* Absorbed algebraic checks M_tilde z - c u_tilde == T_tilde */
        poly_t Hz_rho[2 * PLATRS_K_MAX], tmp;
        commit_eval_ntt_fast(Hz_rho, &H_ntt, z_rho, d);
        vec_k_t kv, kv2;
        vec_l_t lv;
        mat_kl_mul_vec_l(&kv, &pp->A, (const vec_l_t *)z_s1, k, l, d, q);
        vec_add(kv.v, kv.v, z_e1, k, d, q);
        vec_add(kv.v, kv.v, Hz_rho, k, d, q);
        for (int i = 0; i < k; i++) {
            poly_mul(&tmp, &ch_v, &u_hat[i], d, q);
            poly_sub(&kv.v[i], &kv.v[i], &tmp, d, q);
            if (!poly_equal(&kv.v[i], &T_u1[i], d)) ver_ok = 0;
        }
        mat_kl_mul_vec_l(&kv2, &pp->B, (const vec_l_t *)z_s2, k, l, d, q);
        vec_add(kv2.v, kv2.v, z_e2, k, d, q);
        vec_k_t p2_z = kv2;
        vec_add(kv2.v, kv2.v, Hz_rho + k, k, d, q);
        for (int i = 0; i < k; i++) {
            poly_mul(&tmp, &ch_v, &u_hat[k + i], d, q);
            poly_sub(&kv2.v[i], &kv2.v[i], &tmp, d, q);
            if (!poly_equal(&kv2.v[i], &T_u2[i], d)) ver_ok = 0;
        }
        mat_kl_mul_vec_l(&kv, &Aev, (const vec_l_t *)z_s2, k, l, d, q);
        vec_add(kv.v, kv.v, z_etag, k, d, q);
        for (int i = 0; i < k; i++) {
            poly_mul(&tmp, &ch_v, &tau.v[i], d, q);
            poly_sub(&kv.v[i], &kv.v[i], &tmp, d, q);
            if (!poly_equal(&kv.v[i], &T_tag[i], d)) ver_ok = 0;
        }
        mat_kl_transpose_mul(&lv, &pp->B, (const vec_k_t *)z_r, k, l, d, q);
        vec_add(lv.v, lv.v, z_e3, l, d, q);
        for (int i = 0; i < l; i++) {
            poly_mul(&tmp, &ch_v, &c1.v[i], d, q);
            poly_sub(&lv.v[i], &lv.v[i], &tmp, d, q);
            if (!poly_equal(&lv.v[i], &T_c1[i], d)) ver_ok = 0;
        }
        mat_kl_transpose_mul(&lv, &pp->P_TA, (const vec_k_t *)z_r, k, l, d, q);
        vec_add(lv.v, lv.v, z_e4, l, d, q);
        vec_l_t enc_z2;
        mlwe_encode(&enc_z2, &p2_z, pr);
        vec_add(lv.v, lv.v, enc_z2.v, l, d, q);
        for (int i = 0; i < l; i++) {
            poly_mul(&tmp, &ch_v, &c2.v[i], d, q);
            poly_sub(&lv.v[i], &lv.v[i], &tmp, d, q);
            if (!poly_equal(&lv.v[i], &T_c2[i], d)) ver_ok = 0;
        }
    }

    /* Check TA decryption + Judge against ring R: outsider matches NO ring member! */
    vec_k_t rec;
    mlwe_decrypt(&rec, &pp->S_TA, &c1, &c2, pr);
    int matched_any = 0;
    for (int i = 0; i < N; i++) {
        int m = 1;
        for (int j = 0; j < k && m; j++)
            for (int t = 0; t < d; t++) {
                int64_t df = poly_centered(rec.v[j].c[t] - ring[i].P2.v[j].c[t], q);
                if (df < 0) df = -df;
                if (df > 1296) { m = 0; break; }
            }
        if (m) matched_any = 1;
    }
    *judge_acquitted = (matched_any == 0) ? 1 : 0;

    commit_mat_free(&H);
    free(H_ntt.m);
    free(ws);
    free(spf);
    return ver_ok;
}

/* =========================================================================
 * Complete Repaired RB-PLATRS Protocol Implementation (Set-III, d=256, q=8380417)
 *
 * Architectural Repairs:
 *  R1. 2D Bilinear Ring-Accumulator (kappa = 2, B0 x B1 >= N, padded with p_0)
 *      binding public index-free Verify directly to ring membership pi in [0, N)
 *      via sum_{r0, r1} f_{0,r0} f_{1,r1} p_{(r0,r1)} + H z_acc = E_0 + c E_1 + c^2 u_hat,
 *      with E_0 reconstructed deterministically into H_3 (0 transmitted bytes!).
 *  R2. Exact Un-Truncated Masked-Bit Selection Proof: B_bin = G(r_b, b, c_bin)
 *      transmitted in full (k=5 polys), A_bin = G(z_b, f, g) - c B_bin reconstructed
 *      into H_3 (0 transmitted bytes, 0 carry loss, g_{j,r} = f_{j,r}(c - f_{j,r})
 *      computed locally without transmitting g!), and explicit NTT unit check on c.
 *  R3. Inline Linear Ciphertext Coupling (No L2_T / L2_ET): Row 5 checks
 *      T_{c2} = P_TA^T z_r + z_{e4} + encode(B z_{s2} + z_{e2}) - c c_2 directly
 *      on (z_{s2}, z_{e2}), eliminating victim-framing witness decoupling.
 *  R4. Per-Block Tight Gaussian (l_2 + l_inf) Norm Gate on Ternary Encryption
 *      Randomness + Matched Judge Radius (beta_trace_rb = 350,000, uniqueness < 2^-4570),
 *      paired with Zero-Division Relaxed M-SIS Extraction.
 * ========================================================================= */
#define RB_MH         16      /* 2k + l = 16 columns for H (full rank-l M-LWE on 2k rows) */
#define RB_MG         11      /* k + l = 11 columns for G randomness r_b (rank-l M-LWE on k rows) */
#define RB_B_MAX      34      /* supports B0, B1 up to 34 -> N up to 1156 */
#define RB_SIGMA_ENC  1020.0  /* Discrete Gaussian SD for CBD_1 ternary (r, e3, e4) */
#define RB_B_ENC_INF  6120    /* 6 * sigma_enc per-coeff bound */
#define RB_B_ENC_L2SQ (64000LL * 64000LL) /* Euclidean bound on (z_r, z_e3) */
#define RB_SIGMA_SEL  76.0    /* Discrete Gaussian SD for projected zero-sum selector masks */
#define RB_B_SEL_F    480     /* Per-coeff bound on ALL f_{j,r} (r = 0..B_j-1) */
#define RB_B_SEL_FL2SQ (1440LL * 1440LL)  /* Euclidean bound -> ||g_{j,r}||_inf <= 2,080,800 < q/4 */
#define RB_M_JOINT    2.85    /* Joint Lyubashevsky rejection constant for (f_sel, z_enc) */
#define RB_MASK_KEY   2097151 /* 2^21 - 1 uniform mask bound for (s1,e1,s2,e2,etag,rho) */
#define RB_B_KEY_INF  (2097151 - 60)
#define RB_MASK_ACC   2097151 /* 2^21 - 1 uniform mask bound for xi_0 in accumulator */
#define RB_ACC_SHIFT  280     /* Exact HVZK shift cap on ||c*xi_1 + c^2*rho||_inf */
#define RB_B_ACC_INF  (2097151 - 280)
#define RB_MASK_ZB    2097151 /* 2^21 - 1 uniform mask bound for r_a -> z_b */
#define RB_B_SEL_ZB   (2097151 - 60)
#define RB_BETA_TRACE 350000  /* Matched Judge radius (< q/23, collision < 2^-4570) */

/* Precomputed 62-bit exact Cumulative Distribution Tables for D_{Z, 1020} and D_{Z, 76} */
static uint64_t g_cdt_enc[RB_B_ENC_INF + 1];
static uint64_t g_cdt_sel[RB_B_SEL_F + 1];
static int g_cdt_ready = 0;

static void rb_init_cdt(void) {
    if (g_cdt_ready) return;
    const uint64_t SCALE = 1ULL << 62;
    double s_enc = 1.0;
    for (int z = 1; z <= RB_B_ENC_INF; z++)
        s_enc += 2.0 * exp(-((double)z * (double)z) / (2.0 * RB_SIGMA_ENC * RB_SIGMA_ENC));
    double cum = 1.0 / s_enc;
    g_cdt_enc[0] = (uint64_t)(cum * (double)SCALE);
    for (int z = 1; z <= RB_B_ENC_INF; z++) {
        cum += 2.0 * exp(-((double)z * (double)z) / (2.0 * RB_SIGMA_ENC * RB_SIGMA_ENC)) / s_enc;
        g_cdt_enc[z] = (z == RB_B_ENC_INF) ? SCALE : (uint64_t)(cum * (double)SCALE);
    }

    double s_sel = 1.0;
    for (int z = 1; z <= RB_B_SEL_F; z++)
        s_sel += 2.0 * exp(-((double)z * (double)z) / (2.0 * RB_SIGMA_SEL * RB_SIGMA_SEL));
    cum = 1.0 / s_sel;
    g_cdt_sel[0] = (uint64_t)(cum * (double)SCALE);
    for (int z = 1; z <= RB_B_SEL_F; z++) {
        cum += 2.0 * exp(-((double)z * (double)z) / (2.0 * RB_SIGMA_SEL * RB_SIGMA_SEL)) / s_sel;
        g_cdt_sel[z] = (z == RB_B_SEL_F) ? SCALE : (uint64_t)(cum * (double)SCALE);
    }
    g_cdt_ready = 1;
}

static inline int64_t sample_cdt_one(const uint64_t *cdt, int max_z, rng_t *rng) {
    uint64_t w = rng_next(rng);
    int sign = (int)(w & 1ULL);
    uint64_t u = (w >> 1) & ((1ULL << 62) - 1ULL);
    int lo = 0, hi = max_z;
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        if (u < cdt[mid]) hi = mid;
        else              lo = mid + 1;
    }
    if (lo == 0) return 0;
    return sign ? -(int64_t)lo : (int64_t)lo;
}

typedef struct {
    platrs_params_t par;
    mat_kl_t A, B, P_TA;
    mat_kl_t A_ntt, B_ntt, P_TA_ntt;
    mat_ll_t S_TA;           /* ternary eta_TA = 1 */
    commit_mat_t H;          /* 2k x RB_MH */
    commit_mat_t H_ntt;      /* NTT-cached H */
} rb_pp_t;

typedef struct {
    int N, B0, B1, cols_G;
    uint8_t pp_ring_digest[32]; /* SHAKE256 digest binding (pp, ring) into H_3 */
    poly_t *p_ntt;           /* (B0 * B1) * (2k) pre-NTT'd ring public keys */
    commit_mat_t G;          /* k x cols_G */
    commit_mat_t G_ntt;
} rb_ring_ctx_t;

typedef struct {
    vec_k_t tau;
    vec_l_t c1, c2;
    poly_t u_hat[2 * PLATRS_K_MAX];
    poly_t E1[2 * PLATRS_K_MAX];
    poly_t B_bin[PLATRS_K_MAX];
    poly_t c_chal;
    poly_t z_s1[PLATRS_L_MAX], z_e1[PLATRS_K_MAX];
    poly_t z_s2[PLATRS_L_MAX], z_e2[PLATRS_K_MAX];
    poly_t z_etag[PLATRS_K_MAX];
    poly_t z_r[PLATRS_K_MAX], z_e3[PLATRS_L_MAX], z_e4[PLATRS_L_MAX];
    poly_t z_rho[RB_MH];
    poly_t z_acc[RB_MH];
    poly_t z_b[RB_MG];
    poly_t f0[RB_B_MAX], f1[RB_B_MAX]; /* f0[0] and f1[0] reconstructed by verifier */
} rb_sig_t;

static void commit_mat_to_ntt_copy(commit_mat_t *dst, const commit_mat_t *src) {
    *dst = *src;
    size_t n = (size_t)src->rows * (size_t)src->cols;
    dst->m = (poly_t *)malloc(n * sizeof(poly_t));
    for (size_t i = 0; i < n; i++) {
        dst->m[i] = src->m[i];
        ntt_forward(&dst->m[i], src->d);
    }
}

static void commit_eval_ntt_fast(poly_t *out, const commit_mat_t *M_ntt,
                                 const poly_t *x, int d) {
    int rows = M_ntt->rows, cols = M_ntt->cols;
    poly_t *x_ntt = (poly_t *)malloc((size_t)cols * sizeof(poly_t));
    for (int j = 0; j < cols; j++) {
        x_ntt[j] = x[j];
        ntt_forward(&x_ntt[j], d);
    }
    for (int r = 0; r < rows; r++) {
        poly_zero(&out[r], d);
        const poly_t *mrow = M_ntt->m + (size_t)r * (size_t)cols;
        for (int j = 0; j < cols; j++)
            ntt_pointwise_add(&out[r], &mrow[j], &x_ntt[j], d);
        ntt_inverse(&out[r], d);
    }
    free(x_ntt);
}

static void rb_setup(rb_pp_t *rpp, const platrs_params_t *base, rng_t *rng) {
    rpp->par = *base;
    platrs_params_finalize(&rpp->par);
    const int k = rpp->par.k, l = rpp->par.l, d = rpp->par.d;
    const int64_t q = rpp->par.q;
    poly_init_ntt(d, q);
    rb_init_cdt();

    hash_ev_mat(&rpp->A, "RBPLATRS/A", "setup", k, l, d, q);
    hash_ev_mat(&rpp->B, "RBPLATRS/B", "setup", k, l, d, q);

    /* Ternary TA key (eta_TA = 1) */
    poly_t scol[PLATRS_L_MAX], ecol[PLATRS_K_MAX];
    for (int j = 0; j < l; j++) {
        sample_uniform_small(scol, l, d, 1, q, rng);
        for (int i = 0; i < l; i++) rpp->S_TA.m[i][j] = scol[i];
    }
    for (int j = 0; j < l; j++) {
        sample_uniform_small(ecol, k, d, 1, q, rng);
        for (int i = 0; i < k; i++) {
            poly_t acc, tmp;
            poly_zero(&acc, d);
            for (int t = 0; t < l; t++) {
                poly_mul(&tmp, &rpp->B.m[i][t], &rpp->S_TA.m[t][j], d, q);
                poly_add(&acc, &acc, &tmp, d, q);
            }
            poly_add(&rpp->P_TA.m[i][j], &acc, &ecol[i], d, q);
        }
    }

    mat_kl_to_ntt(&rpp->A_ntt, &rpp->A, k, l, d, q);
    mat_kl_to_ntt(&rpp->B_ntt, &rpp->B, k, l, d, q);
    mat_kl_to_ntt(&rpp->P_TA_ntt, &rpp->P_TA, k, l, d, q);

    uint8_t hseed[32];
    platrs_shake256(hseed, 32, (const uint8_t *)"RBPLATRS/H/v1", 13);
    init_any_mat(&rpp->H, 2 * k, RB_MH, d, q, hseed, 32);
    commit_mat_to_ntt_copy(&rpp->H_ntt, &rpp->H);
}

static void rb_pp_free(rb_pp_t *rpp) {
    commit_mat_free(&rpp->H);
    free(rpp->H_ntt.m);
    rpp->H_ntt.m = NULL;
}

static void rb_keygen(platrs_pk_t *pk, platrs_sk_t *sk, const rb_pp_t *rpp, rng_t *rng) {
    const int k = rpp->par.k, l = rpp->par.l, d = rpp->par.d;
    const int64_t q = rpp->par.q;
    sample_uniform_small(sk->s1.v, l, d, rpp->par.eta, q, rng);
    sample_chi(sk->e1.v, k, d, rpp->par.eta, q, rng);
    mat_kl_mul_vec_l_ntt(&pk->P1, &rpp->A_ntt, &sk->s1, k, l, d, q);
    vec_add(pk->P1.v, pk->P1.v, sk->e1.v, k, d, q);

    sample_uniform_small(sk->s2.v, l, d, rpp->par.eta, q, rng);
    sample_chi(sk->e2.v, k, d, rpp->par.eta, q, rng);
    mat_kl_mul_vec_l_ntt(&pk->P2, &rpp->B_ntt, &sk->s2, k, l, d, q);
    vec_add(pk->P2.v, pk->P2.v, sk->e2.v, k, d, q);
}

static void rb_ring_prepare(rb_ring_ctx_t *rc, const rb_pp_t *rpp,
                            const platrs_pk_t *ring, int N) {
    memset(rc, 0, sizeof *rc);
    const int k = rpp->par.k, d = rpp->par.d;
    const int64_t q = rpp->par.q;
    rc->N = N;
    int b0 = 2;
    while (b0 * b0 < N) b0++;
    int b1 = (N + b0 - 1) / b0;
    if (b1 < 2) b1 = 2;
    rc->B0 = b0;
    rc->B1 = b1;
    int cells = b0 * b1;
    rc->p_ntt = (poly_t *)malloc((size_t)cells * (size_t)(2 * k) * sizeof(poly_t));
    for (int idx = 0; idx < cells; idx++) {
        const platrs_pk_t *src = (idx < N) ? &ring[idx] : &ring[0]; /* pad with ring[0] in R! */
        poly_t *dst = rc->p_ntt + (size_t)idx * (size_t)(2 * k);
        for (int i = 0; i < k; i++) {
            dst[i] = src->P1.v[i];
            ntt_forward(&dst[i], d);
            dst[k + i] = src->P2.v[i];
            ntt_forward(&dst[k + i], d);
        }
    }
    int alf = b0 + b1;
    rc->cols_G = RB_MG + 2 * alf;
    uint8_t gseed[32];
    char dom[48];
    snprintf(dom, sizeof dom, "RBPLATRS/G/%d/%d", b0, b1);
    platrs_shake256(gseed, 32, (const uint8_t *)dom, strlen(dom));
    /* Note: commit_mat_init caps cols at COMMIT_MAX_COLS=48 in commit.h; allocate custom if >48 */
    rc->G.rows = k;
    rc->G.cols = rc->cols_G;
    rc->G.d = d;
    rc->G.q = q;
    rc->G.m = (poly_t *)malloc((size_t)k * (size_t)rc->cols_G * sizeof(poly_t));
    rng_t grng;
    rng_seed(&grng, gseed, 32);
    for (int r = 0; r < k; r++)
        for (int c = 0; c < rc->cols_G; c++)
            sample_uniform_range(&rc->G.m[r * rc->cols_G + c], 1, d, q - 1, q, &grng);
    commit_mat_to_ntt_copy(&rc->G_ntt, &rc->G);

    /* Precompute 32-byte SHAKE256 domain digest over public parameters and ring R */
    transcript_t rtr;
    tr_init(&rtr, "RBPLATRS/PP_RING/v1");
    tr_absorb_u64(&rtr, (uint64_t)N);
    for (int i = 0; i < k; i++)
        for (int j = 0; j < rpp->par.l; j++) {
            tr_absorb_poly(&rtr, &rpp->A.m[i][j], d, q);
            tr_absorb_poly(&rtr, &rpp->B.m[i][j], d, q);
            tr_absorb_poly(&rtr, &rpp->P_TA.m[i][j], d, q);
        }
    for (int idx = 0; idx < N; idx++)
        for (int i = 0; i < k; i++) {
            tr_absorb_poly(&rtr, &ring[idx].P1.v[i], d, q);
            tr_absorb_poly(&rtr, &ring[idx].P2.v[i], d, q);
        }
    tr_challenge(&rtr, rc->pp_ring_digest, 32);
}

static void rb_ring_free(rb_ring_ctx_t *rc) {
    free(rc->p_ntt);
    free(rc->G.m);
    free(rc->G_ntt.m);
    memset(rc, 0, sizeof *rc);
}

/* Sample unit-checked sparse weight-omega challenge in R_q^x */
static int rb_challenge_unit(poly_t *c, transcript_t *tr, int d, int64_t q, int omega) {
    uint8_t seed[32];
    if (!tr_challenge(tr, seed, 32)) return 0;
    rng_t crng;
    rng_seed(&crng, seed, 32);
    for (int retry = 0; retry < 32; retry++) {
        poly_zero(c, d);
        int placed = 0;
        while (placed < omega) {
            int idx = (int)rng_below(&crng, d);
            if (c->c[idx] != 0) continue;
            c->c[idx] = (rng_next(&crng) & 1) ? 1 : (q - 1);
            placed++;
        }
        if (poly_is_unit_ntt(c, d)) return 1;
    }
    return 0;
}

/* Exact CDT discrete Gaussian sampler for D_{Z, 1020.0} */
static void sample_gauss_vec(poly_t *v, int npoly, int d, double sigma, int64_t q, rng_t *rng) {
    (void)sigma;
    for (int p = 0; p < npoly; p++) {
        for (int t = 0; t < d; t++) {
            int64_t acc = sample_cdt_one(g_cdt_enc, RB_B_ENC_INF, rng);
            if (acc < 0) acc += q;
            v[p].c[t] = acc;
        }
    }
}

/* Symmetric zero-sum hyperplane Gaussian sampler on H_0 = {sum_{r=0}^{B-1} a_r = 0} */
static void sample_zero_sum_sel_masks(poly_t *a, int B, int d, int64_t q, rng_t *rng) {
    int64_t raw[RB_B_MAX];
    for (int t = 0; t < d; t++) {
        int64_t sum = 0;
        for (int r = 0; r < B; r++) {
            raw[r] = sample_cdt_one(g_cdt_sel, RB_B_SEL_F, rng);
            sum += raw[r];
        }
        /* Nearest-integer mean subtraction on r = 1..B-1, exact negation on r = 0 */
        int64_t s_tail = 0;
        for (int r = 1; r < B; r++) {
            int64_t num = (int64_t)B * raw[r] - sum;
            int64_t ar = (num >= 0) ? ((num + B / 2) / B) : -((-num + B / 2) / B);
            s_tail += ar;
            a[r].c[t] = (ar < 0) ? (ar + q) : ar;
        }
        int64_t a0 = -s_tail;
        a[0].c[t] = (a0 < 0) ? (a0 + q) : a0;
    }
}

/* Bilinear 2D evaluation: out = sum_{r0=0}^{B0-1} u0[r0] * (sum_{r1=0}^{B1-1} u1[r1] * p_ntt[r0*B1+r1]) */
static void rb_bilinear_accum(poly_t *out, const rb_ring_ctx_t *rc,
                              const poly_t *u0, const poly_t *u1, int k, int d) {
    const int B0 = rc->B0, B1 = rc->B1, twok = 2 * k;
    poly_t u0_ntt[RB_B_MAX], u1_ntt[RB_B_MAX];
    for (int r0 = 0; r0 < B0; r0++) { u0_ntt[r0] = u0[r0]; ntt_forward(&u0_ntt[r0], d); }
    for (int r1 = 0; r1 < B1; r1++) { u1_ntt[r1] = u1[r1]; ntt_forward(&u1_ntt[r1], d); }

    poly_t acc_ntt[2 * PLATRS_K_MAX], row_ntt[2 * PLATRS_K_MAX];
    for (int j = 0; j < twok; j++) poly_zero(&acc_ntt[j], d);

    for (int r0 = 0; r0 < B0; r0++) {
        for (int j = 0; j < twok; j++) poly_zero(&row_ntt[j], d);
        for (int r1 = 0; r1 < B1; r1++) {
            const poly_t *pk_cell = rc->p_ntt + (size_t)(r0 * B1 + r1) * (size_t)twok;
            for (int j = 0; j < twok; j++)
                ntt_pointwise_add(&row_ntt[j], &u1_ntt[r1], &pk_cell[j], d);
        }
        for (int j = 0; j < twok; j++)
            ntt_pointwise_add(&acc_ntt[j], &u0_ntt[r0], &row_ntt[j], d);
    }
    for (int j = 0; j < twok; j++) {
        ntt_inverse(&acc_ntt[j], d);
        out[j] = acc_ntt[j];
    }
}

/* Exact bit-packed serialized size of RB-PLATRS signature in bytes */
static size_t rb_sig_bytes(const rb_pp_t *rpp, const rb_ring_ctx_t *rc) {
    const int k = rpp->par.k, l = rpp->par.l, d = rpp->par.d;
    /* mod-q elements (23 bits/coeff): tau(k) + c1(l) + c2(l) + u_hat(2k) + E1(2k) + B_bin(k) = 6k + 2l */
    size_t bits_q = (size_t)(6 * k + 2 * l) * (size_t)d * 23u;
    /* challenge seed / sparse encoding: 32 bytes */
    size_t bits_c = 256u;
    /* z_key + z_rho: (2l + 3k + RB_MH) = 43 polys in [-2097091, 2097091] -> 22 bits/coeff */
    size_t bits_zkey = (size_t)(2 * l + 3 * k + RB_MH) * (size_t)d * 22u;
    /* z_enc (r, e3, e4): (k + 2l) = 17 polys in [-6120, 6120] -> 14 bits/coeff */
    size_t bits_zenc = (size_t)(k + 2 * l) * (size_t)d * 14u;
    /* z_acc: RB_MH = 16 polys in [-2096871, 2096871] -> 22 bits/coeff */
    size_t bits_zacc = (size_t)RB_MH * (size_t)d * 22u;
    /* z_b: RB_MG = 11 polys in [-2097091, 2097091] -> 22 bits/coeff */
    size_t bits_zb = (size_t)RB_MG * (size_t)d * 22u;
    /* f0[1..B0-1] + f1[1..B1-1]: (B0 + B1 - 2) polys in [-480, 480] -> 10 bits/coeff */
    size_t bits_f = (size_t)(rc->B0 + rc->B1 - 2) * (size_t)d * 10u;
    return (bits_q + bits_c + bits_zkey + bits_zenc + bits_zacc + bits_zb + bits_f + 7u) / 8u;
}

static void rb_absorb_all(transcript_t *tr, const char *msg, const char *ev,
                          const rb_pp_t *rpp, const rb_ring_ctx_t *rc,
                          const vec_k_t *tau, const vec_l_t *c1, const vec_l_t *c2,
                          const poly_t *u_hat, const poly_t *E0, const poly_t *E1,
                          const poly_t *B_bin, const poly_t *A_bin,
                          const poly_t *T_u1, const poly_t *T_u2, const poly_t *T_tag,
                          const poly_t *T_c1, const poly_t *T_c2) {
    const int k = rpp->par.k, l = rpp->par.l, d = rpp->par.d;
    const int64_t q = rpp->par.q;
    tr_init(tr, "RBPLATRS/v1");
    tr_absorb(tr, rc->pp_ring_digest, 32);
    tr_absorb(tr, msg, strlen(msg));
    tr_absorb(tr, ev, strlen(ev));
    tr_absorb_u64(tr, (uint64_t)rc->N);
    for (int i = 0; i < k; i++) tr_absorb_poly(tr, &tau->v[i], d, q);
    for (int i = 0; i < l; i++) tr_absorb_poly(tr, &c1->v[i], d, q);
    for (int i = 0; i < l; i++) tr_absorb_poly(tr, &c2->v[i], d, q);
    for (int i = 0; i < 2 * k; i++) tr_absorb_poly(tr, &u_hat[i], d, q);
    for (int i = 0; i < 2 * k; i++) tr_absorb_poly(tr, &E0[i], d, q);
    for (int i = 0; i < 2 * k; i++) tr_absorb_poly(tr, &E1[i], d, q);
    for (int i = 0; i < k; i++) tr_absorb_poly(tr, &B_bin[i], d, q);
    for (int i = 0; i < k; i++) tr_absorb_poly(tr, &A_bin[i], d, q);
    for (int i = 0; i < k; i++) {
        tr_absorb_poly(tr, &T_u1[i], d, q);
        tr_absorb_poly(tr, &T_u2[i], d, q);
        tr_absorb_poly(tr, &T_tag[i], d, q);
    }
    for (int i = 0; i < l; i++) {
        tr_absorb_poly(tr, &T_c1[i], d, q);
        tr_absorb_poly(tr, &T_c2[i], d, q);
    }
}

static int rb_sign(rb_sig_t *sig, const rb_pp_t *rpp, const rb_ring_ctx_t *rc,
                   const platrs_sk_t *sk, const platrs_pk_t *pk, int pi,
                   const char *msg, const char *ev, rng_t *rng, int *attempts_out) {
    if (pi < 0 || pi >= rc->N) return -1;
    const int k = rpp->par.k, l = rpp->par.l, d = rpp->par.d, omega = rpp->par.omega;
    const int64_t q = rpp->par.q;
    const int B0 = rc->B0, B1 = rc->B1, alf = B0 + B1;
    const int pi0 = pi / B1, pi1 = pi % B1;

    mat_kl_t Aev, Aev_ntt;
    hash_ev_mat(&Aev, "RBPLATRS/H1/event", ev, k, l, d, q);
    mat_kl_to_ntt(&Aev_ntt, &Aev, k, l, d, q);

    /* Keyed tag */
    poly_t etag[PLATRS_K_MAX];
    keyed_etag(etag, k, sk->s2.v, l, ev, d, q, rpp->par.eta);
    mat_kl_mul_vec_l_ntt(&sig->tau, &Aev_ntt, &sk->s2, k, l, d, q);
    vec_add(sig->tau.v, sig->tau.v, etag, k, d, q);

    /* CBD_1 ternary TA encryption (eta_enc = 1) with inline P2 = B s2 + e2 */
    poly_t r_enc[PLATRS_K_MAX], e3[PLATRS_L_MAX], e4[PLATRS_L_MAX];
    sample_chi(r_enc, k, d, 1, q, rng);
    sample_chi(e3, l, d, 1, q, rng);
    sample_chi(e4, l, d, 1, q, rng);
    mat_kl_transpose_mul_ntt(&sig->c1, &rpp->B_ntt, (const vec_k_t *)r_enc, k, l, d, q);
    vec_add(sig->c1.v, sig->c1.v, e3, l, d, q);
    mat_kl_transpose_mul_ntt(&sig->c2, &rpp->P_TA_ntt, (const vec_k_t *)r_enc, k, l, d, q);
    vec_add(sig->c2.v, sig->c2.v, e4, l, d, q);
    vec_l_t enc_p2;
    mlwe_encode(&enc_p2, &pk->P2, &rpp->par);
    vec_add(sig->c2.v, sig->c2.v, enc_p2.v, l, d, q);

    /* Key commitment u_hat = (P1, P2) + H * rho (rho in S_3^l x chi_3^{2k}) */
    poly_t rho[RB_MH], Hrho[2 * PLATRS_K_MAX];
    sample_uniform_small(rho, l, d, rpp->par.eta, q, rng);
    sample_chi(rho + l, 2 * k, d, rpp->par.eta, q, rng);
    commit_eval_ntt_fast(Hrho, &rpp->H_ntt, rho, d);
    for (int i = 0; i < k; i++) {
        poly_add(&sig->u_hat[i], &pk->P1.v[i], &Hrho[i], d, q);
        poly_add(&sig->u_hat[k + i], &pk->P2.v[i], &Hrho[k + i], d, q);
    }

    /* One-hot 2D selector vectors b0, b1 */
    poly_t b0_vec[RB_B_MAX], b1_vec[RB_B_MAX];
    for (int r = 0; r < B0; r++) { poly_zero(&b0_vec[r], d); if (r == pi0) b0_vec[r].c[0] = 1; }
    for (int r = 0; r < B1; r++) { poly_zero(&b1_vec[r], d); if (r == pi1) b1_vec[r].c[0] = 1; }

    poly_t *va = (poly_t *)calloc((size_t)rc->cols_G, sizeof(poly_t));
    poly_t *vb = (poly_t *)calloc((size_t)rc->cols_G, sizeof(poly_t));

    int att = 0, ok = 0;
    for (att = 1; att <= 256 && !ok; att++) {
        /* 1. Symmetric zero-sum Gaussian selector masks a0, a1 and commitments A_bin, B_bin */
        poly_t a0[RB_B_MAX], a1[RB_B_MAX], rb[RB_MG], ra[RB_MG];
        sample_zero_sum_sel_masks(a0, B0, d, q, rng);
        sample_zero_sum_sel_masks(a1, B1, d, q, rng);
        sample_uniform_small(rb, l, d, rpp->par.eta, q, rng);
        sample_chi(rb + l, k, d, rpp->par.eta, q, rng);
        sample_uniform_range(ra, RB_MG, d, RB_MASK_ZB, q, rng);

        for (int i = 0; i < RB_MG; i++) { va[i] = ra[i]; vb[i] = rb[i]; }
        for (int r = 0; r < B0; r++) {
            va[RB_MG + r] = a0[r];
            vb[RB_MG + r] = b0_vec[r];
            /* d = -a^2, c_bin = a(1 - 2b) */
            poly_mul(&va[RB_MG + alf + r], &a0[r], &a0[r], d, q);
            poly_neg(&va[RB_MG + alf + r], &va[RB_MG + alf + r], d, q);
            if (r == pi0) poly_neg(&vb[RB_MG + alf + r], &a0[r], d, q);
            else          vb[RB_MG + alf + r] = a0[r];
        }
        for (int r = 0; r < B1; r++) {
            va[RB_MG + B0 + r] = a1[r];
            vb[RB_MG + B0 + r] = b1_vec[r];
            poly_mul(&va[RB_MG + alf + B0 + r], &a1[r], &a1[r], d, q);
            poly_neg(&va[RB_MG + alf + B0 + r], &va[RB_MG + alf + B0 + r], d, q);
            if (r == pi1) poly_neg(&vb[RB_MG + alf + B0 + r], &a1[r], d, q);
            else          vb[RB_MG + alf + B0 + r] = a1[r];
        }
        poly_t A_bin[PLATRS_K_MAX];
        commit_eval_ntt_fast(A_bin, &rc->G_ntt, va, d);
        commit_eval_ntt_fast(sig->B_bin, &rc->G_ntt, vb, d);

        /* 2. 2D Ring-Accumulator degree-0 and degree-1 terms U0, U1 -> E0, E1 */
        poly_t U0[2 * PLATRS_K_MAX], U1_a[2 * PLATRS_K_MAX], U1_b[2 * PLATRS_K_MAX], E0[2 * PLATRS_K_MAX];
        rb_bilinear_accum(U0, rc, a0, a1, k, d);
        rb_bilinear_accum(U1_a, rc, a0, b1_vec, k, d);
        rb_bilinear_accum(U1_b, rc, b0_vec, a1, k, d);
        vec_add(U1_a, U1_a, U1_b, 2 * k, d, q);

        poly_t xi0[RB_MH], xi1[RB_MH], Hxi0[2 * PLATRS_K_MAX], Hxi1[2 * PLATRS_K_MAX];
        sample_uniform_range(xi0, RB_MH, d, RB_MASK_ACC, q, rng);
        sample_uniform_small(xi1, l, d, rpp->par.eta, q, rng);
        sample_chi(xi1 + l, 2 * k, d, rpp->par.eta, q, rng);
        commit_eval_ntt_fast(Hxi0, &rpp->H_ntt, xi0, d);
        commit_eval_ntt_fast(Hxi1, &rpp->H_ntt, xi1, d);
        vec_add(E0, U0, Hxi0, 2 * k, d, q);
        vec_add(sig->E1, U1_a, Hxi1, 2 * k, d, q);

        /* 3. Algebraic layer masks (uniform for key/rho, Gaussian for r/e3/e4) */
        poly_t y_s1[PLATRS_L_MAX], y_e1[PLATRS_K_MAX], y_s2[PLATRS_L_MAX], y_e2[PLATRS_K_MAX];
        poly_t y_etag[PLATRS_K_MAX], y_rho[RB_MH];
        poly_t y_r[PLATRS_K_MAX], y_e3[PLATRS_L_MAX], y_e4[PLATRS_L_MAX];
        sample_uniform_range(y_s1, l, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_e1, k, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_s2, l, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_e2, k, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_etag, k, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_rho, RB_MH, d, RB_MASK_KEY, q, rng);

        sample_gauss_vec(y_r, k, d, RB_SIGMA_ENC, q, rng);
        sample_gauss_vec(y_e3, l, d, RB_SIGMA_ENC, q, rng);
        sample_gauss_vec(y_e4, l, d, RB_SIGMA_ENC, q, rng);

        poly_t Hy_rho[2 * PLATRS_K_MAX], T_u1[PLATRS_K_MAX], T_u2[PLATRS_K_MAX], T_tag[PLATRS_K_MAX];
        poly_t T_c1[PLATRS_L_MAX], T_c2[PLATRS_L_MAX];
        commit_eval_ntt_fast(Hy_rho, &rpp->H_ntt, y_rho, d);
        vec_k_t kv, kv2;
        vec_l_t lv;
        mat_kl_mul_vec_l_ntt(&kv, &rpp->A_ntt, (const vec_l_t *)y_s1, k, l, d, q);
        vec_add(kv.v, kv.v, y_e1, k, d, q);
        vec_add(T_u1, kv.v, Hy_rho, k, d, q);

        mat_kl_mul_vec_l_ntt(&kv2, &rpp->B_ntt, (const vec_l_t *)y_s2, k, l, d, q);
        vec_add(kv2.v, kv2.v, y_e2, k, d, q);
        vec_add(T_u2, kv2.v, Hy_rho + k, k, d, q);

        mat_kl_mul_vec_l_ntt(&kv, &Aev_ntt, (const vec_l_t *)y_s2, k, l, d, q);
        vec_add(T_tag, kv.v, y_etag, k, d, q);

        mat_kl_transpose_mul_ntt(&lv, &rpp->B_ntt, (const vec_k_t *)y_r, k, l, d, q);
        vec_add(T_c1, lv.v, y_e3, l, d, q);

        mat_kl_transpose_mul_ntt(&lv, &rpp->P_TA_ntt, (const vec_k_t *)y_r, k, l, d, q);
        vec_add(T_c2, lv.v, y_e4, l, d, q);
        vec_l_t enc_y2;
        mlwe_encode(&enc_y2, &kv2, &rpp->par);
        vec_add(T_c2, T_c2, enc_y2.v, l, d, q);

        /* 4. Challenge c in R_q^x */
        transcript_t tr;
        rb_absorb_all(&tr, msg, ev, rpp, rc, &sig->tau, &sig->c1, &sig->c2,
                      sig->u_hat, E0, sig->E1, sig->B_bin, A_bin,
                      T_u1, T_u2, T_tag, T_c1, T_c2);
        if (!rb_challenge_unit(&sig->c_chal, &tr, d, q, omega)) continue;
        const poly_t *ch = &sig->c_chal;

        /* 5. Compute responses & per-block rejection gates */
        poly_t tmp, ch_sq;
        poly_mul(&ch_sq, ch, ch, d, q);
        int rej = 0;

        #define UNI_RESP(zarr, yarr, warr, len, bnd) \
            for (int ii = 0; ii < (len) && !rej; ii++) { \
                poly_mul(&tmp, ch, &(warr)[ii], d, q); \
                poly_add(&(zarr)[ii], &(yarr)[ii], &tmp, d, q); \
                if (poly_norm_inf(&(zarr)[ii], d, q) > (bnd)) rej = 1; \
            }
        UNI_RESP(sig->z_s1, y_s1, sk->s1.v, l, RB_B_KEY_INF);
        UNI_RESP(sig->z_e1, y_e1, sk->e1.v, k, RB_B_KEY_INF);
        UNI_RESP(sig->z_s2, y_s2, sk->s2.v, l, RB_B_KEY_INF);
        UNI_RESP(sig->z_e2, y_e2, sk->e2.v, k, RB_B_KEY_INF);
        UNI_RESP(sig->z_etag, y_etag, etag, k, RB_B_KEY_INF);
        UNI_RESP(sig->z_rho, y_rho, rho, RB_MH, RB_B_KEY_INF);
        UNI_RESP(sig->z_b, ra, rb, RB_MG, RB_B_SEL_ZB);
        #undef UNI_RESP
        if (rej) continue;

        /* Accumulator response z_acc = xi0 + c xi1 + c^2 rho (with exact HVZK shift cap) */
        for (int i = 0; i < RB_MH && !rej; i++) {
            poly_t t1, t2, sh;
            poly_mul(&t1, ch, &xi1[i], d, q);
            poly_mul(&t2, &ch_sq, &rho[i], d, q);
            poly_add(&sh, &t1, &t2, d, q);
            if (poly_norm_inf(&sh, d, q) > RB_ACC_SHIFT) { rej = 1; break; }
            poly_add(&sig->z_acc[i], &xi0[i], &sh, d, q);
            if (poly_norm_inf(&sig->z_acc[i], d, q) > RB_B_ACC_INF) rej = 1;
        }
        if (rej) continue;

        /* Selector responses f0[0..B0-1], f1[0..B1-1] + uniform l_inf & l_2 gates on ALL r */
        double sel_log_exp = 0.0;
        for (int r = 0; r < B0 && !rej; r++) {
            if (r == pi0) poly_add(&sig->f0[r], &a0[r], ch, d, q);
            else          sig->f0[r] = a0[r];
            int64_t l2f = 0;
            for (int t = 0; t < d; t++) {
                int64_t fc = poly_centered(sig->f0[r].c[t], q);
                int64_t cc = poly_centered(ch->c[t], q);
                if (fc > RB_B_SEL_F || fc < -RB_B_SEL_F) { rej = 1; break; }
                l2f += fc * fc;
                double vp = (double)cc * (((r == pi0) ? 1.0 : 0.0) - 1.0 / (double)B0);
                sel_log_exp += (-2.0 * (double)fc * vp + vp * vp) / (2.0 * RB_SIGMA_SEL * RB_SIGMA_SEL);
            }
            if (l2f > RB_B_SEL_FL2SQ) rej = 1;
        }
        for (int r = 0; r < B1 && !rej; r++) {
            if (r == pi1) poly_add(&sig->f1[r], &a1[r], ch, d, q);
            else          sig->f1[r] = a1[r];
            int64_t l2f = 0;
            for (int t = 0; t < d; t++) {
                int64_t fc = poly_centered(sig->f1[r].c[t], q);
                int64_t cc = poly_centered(ch->c[t], q);
                if (fc > RB_B_SEL_F || fc < -RB_B_SEL_F) { rej = 1; break; }
                l2f += fc * fc;
                double vp = (double)cc * (((r == pi1) ? 1.0 : 0.0) - 1.0 / (double)B1);
                sel_log_exp += (-2.0 * (double)fc * vp + vp * vp) / (2.0 * RB_SIGMA_SEL * RB_SIGMA_SEL);
            }
            if (l2f > RB_B_SEL_FL2SQ) rej = 1;
        }
        if (rej) continue;

        /* Joint Lyubashevsky Gaussian rejection sampling + Euclidean l_2 & l_inf gate on (z_r, z_e3, z_e4) */
        double dot_zv = 0.0, norm_v2 = 0.0;
        int64_t l2_re3 = 0;
        for (int i = 0; i < k && !rej; i++) {
            poly_mul(&tmp, ch, &r_enc[i], d, q);
            poly_add(&sig->z_r[i], &y_r[i], &tmp, d, q);
            for (int t = 0; t < d; t++) {
                int64_t zc = poly_centered(sig->z_r[i].c[t], q);
                int64_t vc = poly_centered(tmp.c[t], q);
                if (zc > RB_B_ENC_INF || zc < -RB_B_ENC_INF) { rej = 1; break; }
                l2_re3 += zc * zc;
                dot_zv += (double)zc * (double)vc;
                norm_v2 += (double)vc * (double)vc;
            }
        }
        for (int i = 0; i < l && !rej; i++) {
            poly_mul(&tmp, ch, &e3[i], d, q);
            poly_add(&sig->z_e3[i], &y_e3[i], &tmp, d, q);
            for (int t = 0; t < d; t++) {
                int64_t zc = poly_centered(sig->z_e3[i].c[t], q);
                int64_t vc = poly_centered(tmp.c[t], q);
                if (zc > RB_B_ENC_INF || zc < -RB_B_ENC_INF) { rej = 1; break; }
                l2_re3 += zc * zc;
                dot_zv += (double)zc * (double)vc;
                norm_v2 += (double)vc * (double)vc;
            }
        }
        if (l2_re3 > RB_B_ENC_L2SQ) rej = 1;
        for (int i = 0; i < l && !rej; i++) {
            poly_mul(&tmp, ch, &e4[i], d, q);
            poly_add(&sig->z_e4[i], &y_e4[i], &tmp, d, q);
            for (int t = 0; t < d; t++) {
                int64_t zc = poly_centered(sig->z_e4[i].c[t], q);
                int64_t vc = poly_centered(tmp.c[t], q);
                if (zc > RB_B_ENC_INF || zc < -RB_B_ENC_INF) { rej = 1; break; }
                dot_zv += (double)zc * (double)vc;
                norm_v2 += (double)vc * (double)vc;
            }
        }
        if (rej) continue;

        double enc_log_exp = (-2.0 * dot_zv + norm_v2) / (2.0 * RB_SIGMA_ENC * RB_SIGMA_ENC);
        double prob = exp(sel_log_exp + enc_log_exp) / RB_M_JOINT;
        if (prob > 1.0) prob = 1.0;
        double u01 = (double)(rng_next(rng) >> 11) / 9007199254740992.0;
        if (u01 > prob) continue;

        ok = 1;
    }
    free(va);
    free(vb);
    if (attempts_out) *attempts_out = att;
    return ok ? 0 : -2;
}

/* True Public Index-Free Verification (NO signer index, NO rho opening!) */
static int rb_verify(const rb_sig_t *sig, const rb_pp_t *rpp, const rb_ring_ctx_t *rc,
                     const char *msg, const char *ev) {
    const int k = rpp->par.k, l = rpp->par.l, d = rpp->par.d, omega = rpp->par.omega;
    const int64_t q = rpp->par.q;
    const int B0 = rc->B0, B1 = rc->B1, alf = B0 + B1;
    const poly_t *ch = &sig->c_chal;

    /* 1. Verify challenge weight == omega and NTT unit admissibility */
    int wt = 0;
    for (int t = 0; t < d; t++) {
        if (ch->c[t] == 0) continue;
        if (ch->c[t] == 1 || ch->c[t] == q - 1) wt++;
        else return 1;
    }
    if (wt != omega || !poly_is_unit_ntt(ch, d)) return 1;

    /* 2. Per-block tight norm gates (l_inf + Euclidean l_2 on (z_r, z_e3)) */
    for (int i = 0; i < l; i++) {
        if (poly_norm_inf(&sig->z_s1[i], d, q) > RB_B_KEY_INF) return 2;
        if (poly_norm_inf(&sig->z_s2[i], d, q) > RB_B_KEY_INF) return 2;
        if (poly_norm_inf(&sig->z_e4[i], d, q) > RB_B_ENC_INF) return 2;
    }
    for (int i = 0; i < k; i++) {
        if (poly_norm_inf(&sig->z_e1[i], d, q) > RB_B_KEY_INF) return 2;
        if (poly_norm_inf(&sig->z_e2[i], d, q) > RB_B_KEY_INF) return 2;
        if (poly_norm_inf(&sig->z_etag[i], d, q) > RB_B_KEY_INF) return 2;
    }
    for (int i = 0; i < RB_MH; i++) {
        if (poly_norm_inf(&sig->z_rho[i], d, q) > RB_B_KEY_INF) return 2;
        if (poly_norm_inf(&sig->z_acc[i], d, q) > RB_B_ACC_INF) return 2;
    }
    for (int i = 0; i < RB_MG; i++) {
        if (poly_norm_inf(&sig->z_b[i], d, q) > RB_B_SEL_ZB) return 2;
    }
    int64_t l2_re3 = 0;
    for (int i = 0; i < k; i++) {
        for (int t = 0; t < d; t++) {
            int64_t v = poly_centered(sig->z_r[i].c[t], q);
            if (v > RB_B_ENC_INF || v < -RB_B_ENC_INF) return 2;
            l2_re3 += v * v;
        }
    }
    for (int i = 0; i < l; i++) {
        for (int t = 0; t < d; t++) {
            int64_t v = poly_centered(sig->z_e3[i].c[t], q);
            if (v > RB_B_ENC_INF || v < -RB_B_ENC_INF) return 2;
            l2_re3 += v * v;
        }
    }
    if (l2_re3 > RB_B_ENC_L2SQ) return 2;

    /* 3. Reconstruct f0[0], f1[0], enforce l_inf & l_2 bounds on ALL r=0..B_j-1 (preventing f^2 mod q wrap!),
     *    compute g = f(c - f), and reconstruct exact A_bin = G(z_b, f, g) - c B_bin */
    poly_t f0_full[RB_B_MAX], f1_full[RB_B_MAX];
    f0_full[0] = *ch;
    for (int r = 1; r < B0; r++) {
        f0_full[r] = sig->f0[r];
        poly_sub(&f0_full[0], &f0_full[0], &f0_full[r], d, q);
    }
    for (int r = 0; r < B0; r++) {
        int64_t l2f = 0;
        for (int t = 0; t < d; t++) {
            int64_t fc = poly_centered(f0_full[r].c[t], q);
            if (fc > RB_B_SEL_F || fc < -RB_B_SEL_F) return 3;
            l2f += fc * fc;
        }
        if (l2f > RB_B_SEL_FL2SQ) return 3;
    }
    f1_full[0] = *ch;
    for (int r = 1; r < B1; r++) {
        f1_full[r] = sig->f1[r];
        poly_sub(&f1_full[0], &f1_full[0], &f1_full[r], d, q);
    }
    for (int r = 0; r < B1; r++) {
        int64_t l2f = 0;
        for (int t = 0; t < d; t++) {
            int64_t fc = poly_centered(f1_full[r].c[t], q);
            if (fc > RB_B_SEL_F || fc < -RB_B_SEL_F) return 3;
            l2f += fc * fc;
        }
        if (l2f > RB_B_SEL_FL2SQ) return 3;
    }

    poly_t *vf = (poly_t *)calloc((size_t)rc->cols_G, sizeof(poly_t));
    for (int i = 0; i < RB_MG; i++) vf[i] = sig->z_b[i];
    poly_t diff;
    for (int r = 0; r < B0; r++) {
        vf[RB_MG + r] = f0_full[r];
        poly_sub(&diff, ch, &f0_full[r], d, q);
        poly_mul(&vf[RB_MG + alf + r], &f0_full[r], &diff, d, q);
    }
    for (int r = 0; r < B1; r++) {
        vf[RB_MG + B0 + r] = f1_full[r];
        poly_sub(&diff, ch, &f1_full[r], d, q);
        poly_mul(&vf[RB_MG + alf + B0 + r], &f1_full[r], &diff, d, q);
    }
    poly_t A_bin_hat[PLATRS_K_MAX], tmp;
    commit_eval_ntt_fast(A_bin_hat, &rc->G_ntt, vf, d);
    free(vf);
    for (int i = 0; i < k; i++) {
        poly_mul(&tmp, ch, &sig->B_bin[i], d, q);
        poly_sub(&A_bin_hat[i], &A_bin_hat[i], &tmp, d, q);
    }

    /* 4. Reconstruct 2D Bilinear Ring-Accumulator E0_hat = sum f0 f1 p + H z_acc - c E1 - c^2 u_hat */
    poly_t E0_hat[2 * PLATRS_K_MAX], Hz_acc[2 * PLATRS_K_MAX], ch_sq;
    rb_bilinear_accum(E0_hat, rc, f0_full, f1_full, k, d);
    commit_eval_ntt_fast(Hz_acc, &rpp->H_ntt, sig->z_acc, d);
    vec_add(E0_hat, E0_hat, Hz_acc, 2 * k, d, q);
    poly_mul(&ch_sq, ch, ch, d, q);
    for (int i = 0; i < 2 * k; i++) {
        poly_t t1, t2;
        poly_mul(&t1, ch, &sig->E1[i], d, q);
        poly_mul(&t2, &ch_sq, &sig->u_hat[i], d, q);
        poly_sub(&E0_hat[i], &E0_hat[i], &t1, d, q);
        poly_sub(&E0_hat[i], &E0_hat[i], &t2, d, q);
    }

    /* 5. Reconstruct Absorbed Algebraic Commitments T_hat (with Inline Ciphertext Row 5!) */
    mat_kl_t Aev, Aev_ntt;
    hash_ev_mat(&Aev, "RBPLATRS/H1/event", ev, k, l, d, q);
    mat_kl_to_ntt(&Aev_ntt, &Aev, k, l, d, q);

    poly_t Hz_rho[2 * PLATRS_K_MAX], T_u1[PLATRS_K_MAX], T_u2[PLATRS_K_MAX], T_tag[PLATRS_K_MAX];
    poly_t T_c1[PLATRS_L_MAX], T_c2[PLATRS_L_MAX];
    commit_eval_ntt_fast(Hz_rho, &rpp->H_ntt, sig->z_rho, d);

    vec_k_t kv, p2_z;
    vec_l_t lv;
    mat_kl_mul_vec_l_ntt(&kv, &rpp->A_ntt, (const vec_l_t *)sig->z_s1, k, l, d, q);
    vec_add(kv.v, kv.v, sig->z_e1, k, d, q);
    vec_add(kv.v, kv.v, Hz_rho, k, d, q);
    for (int i = 0; i < k; i++) {
        poly_mul(&tmp, ch, &sig->u_hat[i], d, q);
        poly_sub(&T_u1[i], &kv.v[i], &tmp, d, q);
    }

    mat_kl_mul_vec_l_ntt(&p2_z, &rpp->B_ntt, (const vec_l_t *)sig->z_s2, k, l, d, q);
    vec_add(p2_z.v, p2_z.v, sig->z_e2, k, d, q);
    for (int i = 0; i < k; i++) {
        poly_t s2u;
        poly_add(&s2u, &p2_z.v[i], &Hz_rho[k + i], d, q);
        poly_mul(&tmp, ch, &sig->u_hat[k + i], d, q);
        poly_sub(&T_u2[i], &s2u, &tmp, d, q);
    }

    mat_kl_mul_vec_l_ntt(&kv, &Aev_ntt, (const vec_l_t *)sig->z_s2, k, l, d, q);
    vec_add(kv.v, kv.v, sig->z_etag, k, d, q);
    for (int i = 0; i < k; i++) {
        poly_mul(&tmp, ch, &sig->tau.v[i], d, q);
        poly_sub(&T_tag[i], &kv.v[i], &tmp, d, q);
    }

    mat_kl_transpose_mul_ntt(&lv, &rpp->B_ntt, (const vec_k_t *)sig->z_r, k, l, d, q);
    vec_add(lv.v, lv.v, sig->z_e3, l, d, q);
    for (int i = 0; i < l; i++) {
        poly_mul(&tmp, ch, &sig->c1.v[i], d, q);
        poly_sub(&T_c1[i], &lv.v[i], &tmp, d, q);
    }

    /* Inline linear ciphertext check using p2_z = B z_s2 + z_e2 directly! */
    mat_kl_transpose_mul_ntt(&lv, &rpp->P_TA_ntt, (const vec_k_t *)sig->z_r, k, l, d, q);
    vec_add(lv.v, lv.v, sig->z_e4, l, d, q);
    vec_l_t enc_z2;
    mlwe_encode(&enc_z2, &p2_z, &rpp->par);
    vec_add(lv.v, lv.v, enc_z2.v, l, d, q);
    for (int i = 0; i < l; i++) {
        poly_mul(&tmp, ch, &sig->c2.v[i], d, q);
        poly_sub(&T_c2[i], &lv.v[i], &tmp, d, q);
    }

    /* 6. Recompute Fiat-Shamir challenge and enforce exact equality */
    transcript_t tr;
    rb_absorb_all(&tr, msg, ev, rpp, rc, &sig->tau, &sig->c1, &sig->c2,
                  sig->u_hat, E0_hat, sig->E1, sig->B_bin, A_bin_hat,
                  T_u1, T_u2, T_tag, T_c1, T_c2);
    poly_t ch_check;
    if (!rb_challenge_unit(&ch_check, &tr, d, q, omega)) return 4;
    if (!poly_equal(&ch_check, ch, d)) return 4;
    return 0;
}

static int rb_link(const rb_pp_t *rpp, const rb_sig_t *a, const rb_sig_t *b) {
    for (int i = 0; i < rpp->par.k; i++)
        if (!poly_equal(&a->tau.v[i], &b->tau.v[i], rpp->par.d)) return 0;
    return 1;
}

static void rb_open(const rb_pp_t *rpp, const rb_sig_t *sig, vec_k_t *p2_out) {
    mlwe_decrypt(p2_out, &rpp->S_TA, &sig->c1, &sig->c2, &rpp->par);
}

static int rb_judge(const rb_pp_t *rpp, const rb_ring_ctx_t *rc,
                    const platrs_pk_t *ring, const rb_sig_t *sig,
                    const char *msg, const char *ev, int *idx_out) {
    if (idx_out) *idx_out = -1;
    if (rb_verify(sig, rpp, rc, msg, ev) != 0) return -1;
    vec_k_t rec;
    rb_open(rpp, sig, &rec);
    const int k = rpp->par.k, d = rpp->par.d;
    const int64_t q = rpp->par.q;
    int found = -1, matches = 0;
    for (int i = 0; i < rc->N; i++) {
        int m = 1;
        for (int j = 0; j < k && m; j++)
            for (int t = 0; t < d; t++) {
                int64_t df = poly_centered(rec.v[j].c[t] - ring[i].P2.v[j].c[t], q);
                if (df < 0) df = -df;
                if (df > RB_BETA_TRACE) { m = 0; break; }
            }
        if (m) { found = i; matches++; }
    }
    if (matches == 1) {
        if (idx_out) *idx_out = found;
        return 0; /* convict */
    }
    return 1;
}

/* =========================================================================
 * Additional Active End-to-End Evaluation Helpers (Second-Reviewed)
 * ========================================================================= */

/* ATK-4b: Full local Algorithm 1-2 signature verification at B = 500, beta_trace = 1296
 * with y = 0, fresh e_tag (Link = 0), and (r, e3, e4) in S_25. */
static int alg2_b500_noise_evade_full(const platrs_pp_t *pp, const platrs_params_t *pr,
                                      const platrs_pk_t *ring, const platrs_sk_t *sk_att,
                                      int attacker, int N, platrs2_ctx_t *p2ctx,
                                      rng_t *rng, int64_t *max_res_out) {
    const int k = pr->k, l = pr->l, d = pr->d;
    const int64_t q = pr->q;

    commit_mat_t H, H_ntt;
    uint8_t hseed[32];
    platrs_shake256(hseed, 32, (const uint8_t *)"PLATRS/ALG2/H", 13);
    init_any_mat(&H, 2 * k, ALG2_MH, d, q, hseed, 32);
    commit_mat_to_ntt_copy(&H_ntt, &H);

    poly_t rho[ALG2_MH], Hrho[2 * PLATRS_K_MAX], u_hat[2 * PLATRS_K_MAX];
    sample_uniform_small(rho, ALG2_MH, d, pr->eta, q, rng);
    commit_eval_ntt_fast(Hrho, &H_ntt, rho, d);
    for (int i = 0; i < k; i++) {
        poly_add(&u_hat[i], &ring[attacker].P1.v[i], &Hrho[i], d, q);
        poly_add(&u_hat[k + i], &ring[attacker].P2.v[i], &Hrho[k + i], d, q);
    }

    const char *msg = "evade-b500-tx";
    const char *ev  = "ev-double-spend";
    mat_kl_t Aev;
    hash_ev_mat(&Aev, "PLATRS2/H1/event", ev, k, l, d, q);

    poly_t etag_alt[PLATRS_K_MAX], r_p[PLATRS_K_MAX], e3_p[PLATRS_L_MAX], e4_p[PLATRS_L_MAX];
    sample_uniform_small(etag_alt, k, d, pr->eta, q, rng);
    vec_k_t tau;
    mat_kl_mul_vec_l(&tau, &Aev, &sk_att->s2, k, l, d, q);
    vec_add(tau.v, tau.v, etag_alt, k, d, q);

    sample_uniform_range(r_p, k, d, 25, q, rng);
    sample_uniform_range(e3_p, l, d, 25, q, rng);
    sample_uniform_range(e4_p, l, d, 25, q, rng);

    vec_l_t c1, c2, enc;
    mat_kl_transpose_mul(&c1, &pp->B, (const vec_k_t *)r_p, k, l, d, q);
    vec_add(c1.v, c1.v, e3_p, l, d, q);
    mat_kl_transpose_mul(&c2, &pp->P_TA, (const vec_k_t *)r_p, k, l, d, q);
    vec_add(c2.v, c2.v, e4_p, l, d, q);
    mlwe_encode(&enc, &ring[attacker].P2, pr);
    vec_add(c2.v, c2.v, enc.v, l, d, q);

    /* Adversary sets algebraic mask y = 0 -> T_tilde = 0 */
    poly_t T_zero;
    poly_zero(&T_zero, d);

    sel_witness_t *ws = (sel_witness_t *)calloc(1, sizeof(sel_witness_t));
    sel_proof_t *spf = (sel_proof_t *)calloc(1, sizeof(sel_proof_t));
    int digits[SEL_KAPPA_MAX] = {0};
    sel_digits(attacker, p2ctx->kappa, p2ctx->beta, digits);
    sel_commit(&p2ctx->sel, ws, digits, rng);

    transcript_t tr;
    tr_init(&tr, "PLATRS/ALG2");
    tr_absorb(&tr, msg, strlen(msg));
    tr_absorb(&tr, ev, strlen(ev));
    for (int i = 0; i < N; i++) tr_absorb_poly(&tr, &ring[i].P1.v[0], d, q);
    for (int i = 0; i < 2 * k; i++) tr_absorb_poly(&tr, &u_hat[i], d, q);
    for (int i = 0; i < k; i++) tr_absorb_poly(&tr, &tau.v[i], d, q);
    for (int i = 0; i < l; i++) { tr_absorb_poly(&tr, &c1.v[i], d, q); tr_absorb_poly(&tr, &c2.v[i], d, q); }
    for (int i = 0; i < 3 * k + 2 * l; i++) tr_absorb_poly(&tr, &T_zero, d, q);
    sel_absorb(&tr, &p2ctx->sel, ws);

    poly_t ch, xx;
    sparse_chal_platrs(&ch, &tr, d, q, pr->omega);
    tr_challenge_poly(&tr, &xx, d, q, 1);
    sel_respond(spf, &p2ctx->sel, ws, &xx);

    /* Responses z = 0 + c * w */
    poly_t z_s1[PLATRS_L_MAX], z_e1[PLATRS_K_MAX], z_s2[PLATRS_L_MAX], z_e2[PLATRS_K_MAX];
    poly_t z_etag[PLATRS_K_MAX], z_r[PLATRS_K_MAX], z_e3[PLATRS_L_MAX], z_e4[PLATRS_L_MAX];
    poly_t z_rho[ALG2_MH];
    int ver_ok = 1;
    #define MUL_CHK500(zarr, warr, len) \
        for (int ii = 0; ii < (len); ii++) { \
            poly_mul(&(zarr)[ii], &ch, &(warr)[ii], d, q); \
            if (poly_norm_inf(&(zarr)[ii], d, q) > 500) ver_ok = 0; \
        }
    MUL_CHK500(z_s1, sk_att->s1.v, l);
    MUL_CHK500(z_e1, sk_att->e1.v, k);
    MUL_CHK500(z_s2, sk_att->s2.v, l);
    MUL_CHK500(z_e2, sk_att->e2.v, k);
    MUL_CHK500(z_etag, etag_alt, k);
    MUL_CHK500(z_r, r_p, k);
    MUL_CHK500(z_e3, e3_p, l);
    MUL_CHK500(z_e4, e4_p, l);
    MUL_CHK500(z_rho, rho, ALG2_MH);
    #undef MUL_CHK500

    /* Run full Algorithm 2 verifier equations M_tilde z - c u_tilde == T_tilde (= 0) + selection checks */
    if (!sel_rowsum_ok(&p2ctx->sel, spf, &xx)) ver_ok = 0;
    if (!sel_open(&p2ctx->sel, spf, &xx, (int64_t)1 << (p2ctx->sel.KA - 1), NULL)) ver_ok = 0;

    poly_t Hz_rho[2 * PLATRS_K_MAX], tmp;
    commit_eval_ntt_fast(Hz_rho, &H_ntt, z_rho, d);
    vec_k_t kv, kv2;
    vec_l_t lv;
    mat_kl_mul_vec_l(&kv, &pp->A, (const vec_l_t *)z_s1, k, l, d, q);
    vec_add(kv.v, kv.v, z_e1, k, d, q);
    vec_add(kv.v, kv.v, Hz_rho, k, d, q);
    for (int i = 0; i < k; i++) {
        poly_mul(&tmp, &ch, &u_hat[i], d, q);
        poly_sub(&kv.v[i], &kv.v[i], &tmp, d, q);
        if (!poly_equal(&kv.v[i], &T_zero, d)) ver_ok = 0;
    }
    mat_kl_mul_vec_l(&kv2, &pp->B, (const vec_l_t *)z_s2, k, l, d, q);
    vec_add(kv2.v, kv2.v, z_e2, k, d, q);
    vec_k_t p2_z = kv2;
    vec_add(kv2.v, kv2.v, Hz_rho + k, k, d, q);
    for (int i = 0; i < k; i++) {
        poly_mul(&tmp, &ch, &u_hat[k + i], d, q);
        poly_sub(&kv2.v[i], &kv2.v[i], &tmp, d, q);
        if (!poly_equal(&kv2.v[i], &T_zero, d)) ver_ok = 0;
    }
    mat_kl_mul_vec_l(&kv, &Aev, (const vec_l_t *)z_s2, k, l, d, q);
    vec_add(kv.v, kv.v, z_etag, k, d, q);
    for (int i = 0; i < k; i++) {
        poly_mul(&tmp, &ch, &tau.v[i], d, q);
        poly_sub(&kv.v[i], &kv.v[i], &tmp, d, q);
        if (!poly_equal(&kv.v[i], &T_zero, d)) ver_ok = 0;
    }
    mat_kl_transpose_mul(&lv, &pp->B, (const vec_k_t *)z_r, k, l, d, q);
    vec_add(lv.v, lv.v, z_e3, l, d, q);
    for (int i = 0; i < l; i++) {
        poly_mul(&tmp, &ch, &c1.v[i], d, q);
        poly_sub(&lv.v[i], &lv.v[i], &tmp, d, q);
        if (!poly_equal(&lv.v[i], &T_zero, d)) ver_ok = 0;
    }
    mat_kl_transpose_mul(&lv, &pp->P_TA, (const vec_k_t *)z_r, k, l, d, q);
    vec_add(lv.v, lv.v, z_e4, l, d, q);
    vec_l_t enc_z2;
    mlwe_encode(&enc_z2, &p2_z, pr);
    vec_add(lv.v, lv.v, enc_z2.v, l, d, q);
    for (int i = 0; i < l; i++) {
        poly_mul(&tmp, &ch, &c2.v[i], d, q);
        poly_sub(&lv.v[i], &lv.v[i], &tmp, d, q);
        if (!poly_equal(&lv.v[i], &T_zero, d)) ver_ok = 0;
    }

    vec_k_t rec;
    mlwe_decrypt(&rec, &pp->S_TA, &c1, &c2, pr);
    int64_t max_res = 0;
    for (int j = 0; j < k; j++)
        for (int c = 0; c < d; c++) {
            int64_t df = llabs(poly_centered(rec.v[j].c[c] - ring[attacker].P2.v[j].c[c], q));
            if (df > max_res) max_res = df;
        }
    *max_res_out = max_res;

    int matched_any = 0;
    for (int i = 0; i < N; i++) {
        int m = 1;
        for (int j = 0; j < k && m; j++)
            for (int c = 0; c < d; c++)
                if (llabs(poly_centered(rec.v[j].c[c] - ring[i].P2.v[j].c[c], q)) > 1296)
                    m = 0;
        if (m) matched_any = 1;
    }

    commit_mat_free(&H);
    free(H_ntt.m);
    free(ws);
    free(spf);
    return (ver_ok && !matched_any) ? 1 : 0;
}

/* Defense 2: Active non-binary selector prover against RB-PLATRS.
 * Commits honestly before H_3 to non-binary b0[1] = b_bad in {2..6}, b0[0] = 1 - b_bad,
 * passes all norm gates in Steps 1-3 of rb_verify, and tests whether rb_verify rejects. */
static int rb_active_nonbinary_attempt(rb_sig_t *sig, const rb_pp_t *rpp, const rb_ring_ctx_t *rc,
                                       const platrs_sk_t *sk, const platrs_pk_t *pk, int pi,
                                       int64_t b_bad, const char *msg, const char *ev, rng_t *rng) {
    const int k = rpp->par.k, l = rpp->par.l, d = rpp->par.d, omega = rpp->par.omega;
    const int64_t q = rpp->par.q;
    const int B0 = rc->B0, B1 = rc->B1, alf = B0 + B1;
    const int pi1 = pi % B1;

    mat_kl_t Aev, Aev_ntt;
    hash_ev_mat(&Aev, "RBPLATRS/H1/event", ev, k, l, d, q);
    mat_kl_to_ntt(&Aev_ntt, &Aev, k, l, d, q);

    poly_t etag[PLATRS_K_MAX];
    keyed_etag(etag, k, sk->s2.v, l, ev, d, q, rpp->par.eta);
    mat_kl_mul_vec_l_ntt(&sig->tau, &Aev_ntt, &sk->s2, k, l, d, q);
    vec_add(sig->tau.v, sig->tau.v, etag, k, d, q);

    poly_t r_enc[PLATRS_K_MAX], e3[PLATRS_L_MAX], e4[PLATRS_L_MAX];
    sample_chi(r_enc, k, d, 1, q, rng);
    sample_chi(e3, l, d, 1, q, rng);
    sample_chi(e4, l, d, 1, q, rng);
    mat_kl_transpose_mul_ntt(&sig->c1, &rpp->B_ntt, (const vec_k_t *)r_enc, k, l, d, q);
    vec_add(sig->c1.v, sig->c1.v, e3, l, d, q);
    mat_kl_transpose_mul_ntt(&sig->c2, &rpp->P_TA_ntt, (const vec_k_t *)r_enc, k, l, d, q);
    vec_add(sig->c2.v, sig->c2.v, e4, l, d, q);
    vec_l_t enc_p2;
    mlwe_encode(&enc_p2, &pk->P2, &rpp->par);
    vec_add(sig->c2.v, sig->c2.v, enc_p2.v, l, d, q);

    poly_t rho[RB_MH], Hrho[2 * PLATRS_K_MAX];
    sample_uniform_small(rho, l, d, rpp->par.eta, q, rng);
    sample_chi(rho + l, 2 * k, d, rpp->par.eta, q, rng);
    commit_eval_ntt_fast(Hrho, &rpp->H_ntt, rho, d);
    for (int i = 0; i < k; i++) {
        poly_add(&sig->u_hat[i], &pk->P1.v[i], &Hrho[i], d, q);
        poly_add(&sig->u_hat[k + i], &pk->P2.v[i], &Hrho[k + i], d, q);
    }

    /* Non-binary b0: b0[1] = b_bad in {2..6}, b0[0] = 1 - b_bad (sum = 1, b^2 != b!) */
    poly_t b0_vec[RB_B_MAX], b1_vec[RB_B_MAX];
    for (int r = 0; r < B0; r++) poly_zero(&b0_vec[r], d);
    b0_vec[1].c[0] = b_bad;
    b0_vec[0].c[0] = (q + 1 - b_bad) % q;
    for (int r = 0; r < B1; r++) { poly_zero(&b1_vec[r], d); if (r == pi1) b1_vec[r].c[0] = 1; }

    poly_t *va = (poly_t *)calloc((size_t)rc->cols_G, sizeof(poly_t));
    poly_t *vb = (poly_t *)calloc((size_t)rc->cols_G, sizeof(poly_t));
    int built = 0;
    for (int att = 0; att < 32 && !built; att++) {
        poly_t a0[RB_B_MAX], a1[RB_B_MAX], rb[RB_MG], ra[RB_MG];
        poly_zero(&a0[0], d);
        for (int r = 1; r < B0; r++) {
            sample_uniform_range(&a0[r], 1, d, 20, q, rng);
            poly_sub(&a0[0], &a0[0], &a0[r], d, q);
        }
        poly_zero(&a1[0], d);
        for (int r = 1; r < B1; r++) {
            sample_uniform_range(&a1[r], 1, d, 20, q, rng);
            poly_sub(&a1[0], &a1[0], &a1[r], d, q);
        }
        sample_uniform_small(rb, l, d, rpp->par.eta, q, rng);
        sample_chi(rb + l, k, d, rpp->par.eta, q, rng);
        sample_uniform_range(ra, RB_MG, d, RB_MASK_ZB, q, rng);

        for (int i = 0; i < RB_MG; i++) { va[i] = ra[i]; vb[i] = rb[i]; }
        for (int r = 0; r < B0; r++) {
            va[RB_MG + r] = a0[r];
            vb[RB_MG + r] = b0_vec[r];
            poly_mul(&va[RB_MG + alf + r], &a0[r], &a0[r], d, q);
            poly_neg(&va[RB_MG + alf + r], &va[RB_MG + alf + r], d, q);
            poly_t two_ab;
            poly_mul(&two_ab, &a0[r], &b0_vec[r], d, q);
            poly_add(&two_ab, &two_ab, &two_ab, d, q);
            poly_sub(&vb[RB_MG + alf + r], &a0[r], &two_ab, d, q);
        }
        for (int r = 0; r < B1; r++) {
            va[RB_MG + B0 + r] = a1[r];
            vb[RB_MG + B0 + r] = b1_vec[r];
            poly_mul(&va[RB_MG + alf + B0 + r], &a1[r], &a1[r], d, q);
            poly_neg(&va[RB_MG + alf + B0 + r], &va[RB_MG + alf + B0 + r], d, q);
            if (r == pi1) poly_neg(&vb[RB_MG + alf + B0 + r], &a1[r], d, q);
            else          vb[RB_MG + alf + B0 + r] = a1[r];
        }
        poly_t A_bin[PLATRS_K_MAX];
        commit_eval_ntt_fast(A_bin, &rc->G_ntt, va, d);
        commit_eval_ntt_fast(sig->B_bin, &rc->G_ntt, vb, d);

        poly_t U0[2 * PLATRS_K_MAX], U1_a[2 * PLATRS_K_MAX], U1_b[2 * PLATRS_K_MAX], E0[2 * PLATRS_K_MAX];
        rb_bilinear_accum(U0, rc, a0, a1, k, d);
        rb_bilinear_accum(U1_a, rc, a0, b1_vec, k, d);
        rb_bilinear_accum(U1_b, rc, b0_vec, a1, k, d);
        vec_add(U1_a, U1_a, U1_b, 2 * k, d, q);

        poly_t xi0[RB_MH], xi1[RB_MH], Hxi0[2 * PLATRS_K_MAX], Hxi1[2 * PLATRS_K_MAX];
        sample_uniform_range(xi0, RB_MH, d, RB_MASK_ACC, q, rng);
        sample_uniform_small(xi1, l, d, rpp->par.eta, q, rng);
        sample_chi(xi1 + l, 2 * k, d, rpp->par.eta, q, rng);
        commit_eval_ntt_fast(Hxi0, &rpp->H_ntt, xi0, d);
        commit_eval_ntt_fast(Hxi1, &rpp->H_ntt, xi1, d);
        vec_add(E0, U0, Hxi0, 2 * k, d, q);
        vec_add(sig->E1, U1_a, Hxi1, 2 * k, d, q);

        poly_t y_s1[PLATRS_L_MAX], y_e1[PLATRS_K_MAX], y_s2[PLATRS_L_MAX], y_e2[PLATRS_K_MAX];
        poly_t y_etag[PLATRS_K_MAX], y_rho[RB_MH];
        poly_t y_r[PLATRS_K_MAX], y_e3[PLATRS_L_MAX], y_e4[PLATRS_L_MAX];
        sample_uniform_range(y_s1, l, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_e1, k, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_s2, l, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_e2, k, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_etag, k, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_rho, RB_MH, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_r, k, d, 500, q, rng);
        sample_uniform_range(y_e3, l, d, 500, q, rng);
        sample_uniform_range(y_e4, l, d, 500, q, rng);

        poly_t Hy_rho[2 * PLATRS_K_MAX], T_u1[PLATRS_K_MAX], T_u2[PLATRS_K_MAX], T_tag[PLATRS_K_MAX];
        poly_t T_c1[PLATRS_L_MAX], T_c2[PLATRS_L_MAX];
        commit_eval_ntt_fast(Hy_rho, &rpp->H_ntt, y_rho, d);
        vec_k_t kv, kv2;
        vec_l_t lv;
        mat_kl_mul_vec_l_ntt(&kv, &rpp->A_ntt, (const vec_l_t *)y_s1, k, l, d, q);
        vec_add(kv.v, kv.v, y_e1, k, d, q);
        vec_add(T_u1, kv.v, Hy_rho, k, d, q);
        mat_kl_mul_vec_l_ntt(&kv2, &rpp->B_ntt, (const vec_l_t *)y_s2, k, l, d, q);
        vec_add(kv2.v, kv2.v, y_e2, k, d, q);
        vec_add(T_u2, kv2.v, Hy_rho + k, k, d, q);
        mat_kl_mul_vec_l_ntt(&kv, &Aev_ntt, (const vec_l_t *)y_s2, k, l, d, q);
        vec_add(T_tag, kv.v, y_etag, k, d, q);
        mat_kl_transpose_mul_ntt(&lv, &rpp->B_ntt, (const vec_k_t *)y_r, k, l, d, q);
        vec_add(T_c1, lv.v, y_e3, l, d, q);
        mat_kl_transpose_mul_ntt(&lv, &rpp->P_TA_ntt, (const vec_k_t *)y_r, k, l, d, q);
        vec_add(T_c2, lv.v, y_e4, l, d, q);
        vec_l_t enc_y2;
        mlwe_encode(&enc_y2, &kv2, &rpp->par);
        vec_add(T_c2, T_c2, enc_y2.v, l, d, q);

        transcript_t tr;
        rb_absorb_all(&tr, msg, ev, rpp, rc, &sig->tau, &sig->c1, &sig->c2,
                      sig->u_hat, E0, sig->E1, sig->B_bin, A_bin,
                      T_u1, T_u2, T_tag, T_c1, T_c2);
        if (!rb_challenge_unit(&sig->c_chal, &tr, d, q, omega)) continue;
        const poly_t *ch = &sig->c_chal;

        poly_t tmp, ch_sq;
        poly_mul(&ch_sq, ch, ch, d, q);
        int rej = 0;
        #define ACT_RESP(zarr, yarr, warr, len, bnd) \
            for (int ii = 0; ii < (len) && !rej; ii++) { \
                poly_mul(&tmp, ch, &(warr)[ii], d, q); \
                poly_add(&(zarr)[ii], &(yarr)[ii], &tmp, d, q); \
                if (poly_norm_inf(&(zarr)[ii], d, q) > (bnd)) rej = 1; \
            }
        ACT_RESP(sig->z_s1, y_s1, sk->s1.v, l, RB_B_KEY_INF);
        ACT_RESP(sig->z_e1, y_e1, sk->e1.v, k, RB_B_KEY_INF);
        ACT_RESP(sig->z_s2, y_s2, sk->s2.v, l, RB_B_KEY_INF);
        ACT_RESP(sig->z_e2, y_e2, sk->e2.v, k, RB_B_KEY_INF);
        ACT_RESP(sig->z_etag, y_etag, etag, k, RB_B_KEY_INF);
        ACT_RESP(sig->z_rho, y_rho, rho, RB_MH, RB_B_KEY_INF);
        ACT_RESP(sig->z_b, ra, rb, RB_MG, RB_B_SEL_ZB);
        ACT_RESP(sig->z_r, y_r, r_enc, k, RB_B_ENC_INF);
        ACT_RESP(sig->z_e3, y_e3, e3, l, RB_B_ENC_INF);
        ACT_RESP(sig->z_e4, y_e4, e4, l, RB_B_ENC_INF);
        #undef ACT_RESP
        if (rej) continue;
        for (int i = 0; i < RB_MH && !rej; i++) {
            poly_t t1, t2, sh;
            poly_mul(&t1, ch, &xi1[i], d, q);
            poly_mul(&t2, &ch_sq, &rho[i], d, q);
            poly_add(&sh, &t1, &t2, d, q);
            poly_add(&sig->z_acc[i], &xi0[i], &sh, d, q);
            if (poly_norm_inf(&sig->z_acc[i], d, q) > RB_B_ACC_INF) rej = 1;
        }
        if (rej) continue;
        for (int r = 0; r < B0; r++) {
            poly_mul(&tmp, ch, &b0_vec[r], d, q);
            poly_add(&sig->f0[r], &a0[r], &tmp, d, q);
        }
        for (int r = 0; r < B1; r++) {
            poly_mul(&tmp, ch, &b1_vec[r], d, q);
            poly_add(&sig->f1[r], &a1[r], &tmp, d, q);
        }
        built = 1;
    }
    free(va);
    free(vb);
    return built;
}

/* Defense 3: Active ATK-3-style c2 substitution prover against RB-PLATRS.
 * Commits honestly to u_hat = ring[signer] + H*rho (so E0, T_u1, T_u2, T_tag, T_c1 all match),
 * while encrypting ring[victim].P2 in c2. */
static int rb_active_c2_frame_attempt(rb_sig_t *sig, const rb_pp_t *rpp, const rb_ring_ctx_t *rc,
                                      const platrs_sk_t *sk_att, const platrs_pk_t *pk_att,
                                      const platrs_pk_t *pk_vic, int pi,
                                      const char *msg, const char *ev, rng_t *rng) {
    const int k = rpp->par.k, l = rpp->par.l, d = rpp->par.d, omega = rpp->par.omega;
    const int64_t q = rpp->par.q;
    const int B0 = rc->B0, B1 = rc->B1, alf = B0 + B1;
    const int pi0 = pi / B1, pi1 = pi % B1;

    mat_kl_t Aev, Aev_ntt;
    hash_ev_mat(&Aev, "RBPLATRS/H1/event", ev, k, l, d, q);
    mat_kl_to_ntt(&Aev_ntt, &Aev, k, l, d, q);

    poly_t etag[PLATRS_K_MAX];
    keyed_etag(etag, k, sk_att->s2.v, l, ev, d, q, rpp->par.eta);
    mat_kl_mul_vec_l_ntt(&sig->tau, &Aev_ntt, &sk_att->s2, k, l, d, q);
    vec_add(sig->tau.v, sig->tau.v, etag, k, d, q);

    poly_t r_enc[PLATRS_K_MAX], e3[PLATRS_L_MAX], e4[PLATRS_L_MAX];
    sample_chi(r_enc, k, d, 1, q, rng);
    sample_chi(e3, l, d, 1, q, rng);
    sample_chi(e4, l, d, 1, q, rng);
    mat_kl_transpose_mul_ntt(&sig->c1, &rpp->B_ntt, (const vec_k_t *)r_enc, k, l, d, q);
    vec_add(sig->c1.v, sig->c1.v, e3, l, d, q);
    mat_kl_transpose_mul_ntt(&sig->c2, &rpp->P_TA_ntt, (const vec_k_t *)r_enc, k, l, d, q);
    vec_add(sig->c2.v, sig->c2.v, e4, l, d, q);
    /* Substitute victim's P2 into c2 while keeping honest u_hat for pk_att! */
    vec_l_t enc_vic;
    mlwe_encode(&enc_vic, &pk_vic->P2, &rpp->par);
    vec_add(sig->c2.v, sig->c2.v, enc_vic.v, l, d, q);

    poly_t rho[RB_MH], Hrho[2 * PLATRS_K_MAX];
    sample_uniform_small(rho, l, d, rpp->par.eta, q, rng);
    sample_chi(rho + l, 2 * k, d, rpp->par.eta, q, rng);
    commit_eval_ntt_fast(Hrho, &rpp->H_ntt, rho, d);
    for (int i = 0; i < k; i++) {
        poly_add(&sig->u_hat[i], &pk_att->P1.v[i], &Hrho[i], d, q);
        poly_add(&sig->u_hat[k + i], &pk_att->P2.v[i], &Hrho[k + i], d, q);
    }

    poly_t b0_vec[RB_B_MAX], b1_vec[RB_B_MAX];
    for (int r = 0; r < B0; r++) { poly_zero(&b0_vec[r], d); if (r == pi0) b0_vec[r].c[0] = 1; }
    for (int r = 0; r < B1; r++) { poly_zero(&b1_vec[r], d); if (r == pi1) b1_vec[r].c[0] = 1; }

    poly_t *va = (poly_t *)calloc((size_t)rc->cols_G, sizeof(poly_t));
    poly_t *vb = (poly_t *)calloc((size_t)rc->cols_G, sizeof(poly_t));
    int built = 0;
    for (int att = 0; att < 32 && !built; att++) {
        poly_t a0[RB_B_MAX], a1[RB_B_MAX], rb[RB_MG], ra[RB_MG];
        sample_zero_sum_sel_masks(a0, B0, d, q, rng);
        sample_zero_sum_sel_masks(a1, B1, d, q, rng);
        sample_uniform_small(rb, l, d, rpp->par.eta, q, rng);
        sample_chi(rb + l, k, d, rpp->par.eta, q, rng);
        sample_uniform_range(ra, RB_MG, d, RB_MASK_ZB, q, rng);
        for (int i = 0; i < RB_MG; i++) { va[i] = ra[i]; vb[i] = rb[i]; }
        for (int r = 0; r < B0; r++) {
            va[RB_MG + r] = a0[r]; vb[RB_MG + r] = b0_vec[r];
            poly_mul(&va[RB_MG + alf + r], &a0[r], &a0[r], d, q);
            poly_neg(&va[RB_MG + alf + r], &va[RB_MG + alf + r], d, q);
            if (r == pi0) poly_neg(&vb[RB_MG + alf + r], &a0[r], d, q);
            else          vb[RB_MG + alf + r] = a0[r];
        }
        for (int r = 0; r < B1; r++) {
            va[RB_MG + B0 + r] = a1[r]; vb[RB_MG + B0 + r] = b1_vec[r];
            poly_mul(&va[RB_MG + alf + B0 + r], &a1[r], &a1[r], d, q);
            poly_neg(&va[RB_MG + alf + B0 + r], &va[RB_MG + alf + B0 + r], d, q);
            if (r == pi1) poly_neg(&vb[RB_MG + alf + B0 + r], &a1[r], d, q);
            else          vb[RB_MG + alf + B0 + r] = a1[r];
        }
        poly_t A_bin[PLATRS_K_MAX];
        commit_eval_ntt_fast(A_bin, &rc->G_ntt, va, d);
        commit_eval_ntt_fast(sig->B_bin, &rc->G_ntt, vb, d);

        poly_t U0[2 * PLATRS_K_MAX], U1_a[2 * PLATRS_K_MAX], U1_b[2 * PLATRS_K_MAX], E0[2 * PLATRS_K_MAX];
        rb_bilinear_accum(U0, rc, a0, a1, k, d);
        rb_bilinear_accum(U1_a, rc, a0, b1_vec, k, d);
        rb_bilinear_accum(U1_b, rc, b0_vec, a1, k, d);
        vec_add(U1_a, U1_a, U1_b, 2 * k, d, q);
        poly_t xi0[RB_MH], xi1[RB_MH], Hxi0[2 * PLATRS_K_MAX], Hxi1[2 * PLATRS_K_MAX];
        sample_uniform_range(xi0, RB_MH, d, RB_MASK_ACC, q, rng);
        sample_uniform_small(xi1, l, d, rpp->par.eta, q, rng);
        sample_chi(xi1 + l, 2 * k, d, rpp->par.eta, q, rng);
        commit_eval_ntt_fast(Hxi0, &rpp->H_ntt, xi0, d);
        commit_eval_ntt_fast(Hxi1, &rpp->H_ntt, xi1, d);
        vec_add(E0, U0, Hxi0, 2 * k, d, q);
        vec_add(sig->E1, U1_a, Hxi1, 2 * k, d, q);

        poly_t y_s1[PLATRS_L_MAX], y_e1[PLATRS_K_MAX], y_s2[PLATRS_L_MAX], y_e2[PLATRS_K_MAX];
        poly_t y_etag[PLATRS_K_MAX], y_rho[RB_MH];
        poly_t y_r[PLATRS_K_MAX], y_e3[PLATRS_L_MAX], y_e4[PLATRS_L_MAX];
        sample_uniform_range(y_s1, l, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_e1, k, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_s2, l, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_e2, k, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_etag, k, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_rho, RB_MH, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_r, k, d, 500, q, rng);
        sample_uniform_range(y_e3, l, d, 500, q, rng);
        sample_uniform_range(y_e4, l, d, 500, q, rng);

        poly_t Hy_rho[2 * PLATRS_K_MAX], T_u1[PLATRS_K_MAX], T_u2[PLATRS_K_MAX], T_tag[PLATRS_K_MAX];
        poly_t T_c1[PLATRS_L_MAX], T_c2[PLATRS_L_MAX];
        commit_eval_ntt_fast(Hy_rho, &rpp->H_ntt, y_rho, d);
        vec_k_t kv, kv2;
        vec_l_t lv;
        mat_kl_mul_vec_l_ntt(&kv, &rpp->A_ntt, (const vec_l_t *)y_s1, k, l, d, q);
        vec_add(kv.v, kv.v, y_e1, k, d, q);
        vec_add(T_u1, kv.v, Hy_rho, k, d, q);
        mat_kl_mul_vec_l_ntt(&kv2, &rpp->B_ntt, (const vec_l_t *)y_s2, k, l, d, q);
        vec_add(kv2.v, kv2.v, y_e2, k, d, q);
        vec_add(T_u2, kv2.v, Hy_rho + k, k, d, q);
        mat_kl_mul_vec_l_ntt(&kv, &Aev_ntt, (const vec_l_t *)y_s2, k, l, d, q);
        vec_add(T_tag, kv.v, y_etag, k, d, q);
        mat_kl_transpose_mul_ntt(&lv, &rpp->B_ntt, (const vec_k_t *)y_r, k, l, d, q);
        vec_add(T_c1, lv.v, y_e3, l, d, q);
        mat_kl_transpose_mul_ntt(&lv, &rpp->P_TA_ntt, (const vec_k_t *)y_r, k, l, d, q);
        vec_add(T_c2, lv.v, y_e4, l, d, q);
        vec_l_t enc_y2;
        mlwe_encode(&enc_y2, &kv2, &rpp->par);
        vec_add(T_c2, T_c2, enc_y2.v, l, d, q);

        transcript_t tr;
        rb_absorb_all(&tr, msg, ev, rpp, rc, &sig->tau, &sig->c1, &sig->c2,
                      sig->u_hat, E0, sig->E1, sig->B_bin, A_bin,
                      T_u1, T_u2, T_tag, T_c1, T_c2);
        if (!rb_challenge_unit(&sig->c_chal, &tr, d, q, omega)) continue;
        const poly_t *ch = &sig->c_chal;

        poly_t tmp, ch_sq;
        poly_mul(&ch_sq, ch, ch, d, q);
        int rej = 0;
        #define FRM_RESP(zarr, yarr, warr, len, bnd) \
            for (int ii = 0; ii < (len) && !rej; ii++) { \
                poly_mul(&tmp, ch, &(warr)[ii], d, q); \
                poly_add(&(zarr)[ii], &(yarr)[ii], &tmp, d, q); \
                if (poly_norm_inf(&(zarr)[ii], d, q) > (bnd)) rej = 1; \
            }
        FRM_RESP(sig->z_s1, y_s1, sk_att->s1.v, l, RB_B_KEY_INF);
        FRM_RESP(sig->z_e1, y_e1, sk_att->e1.v, k, RB_B_KEY_INF);
        FRM_RESP(sig->z_s2, y_s2, sk_att->s2.v, l, RB_B_KEY_INF);
        FRM_RESP(sig->z_e2, y_e2, sk_att->e2.v, k, RB_B_KEY_INF);
        FRM_RESP(sig->z_etag, y_etag, etag, k, RB_B_KEY_INF);
        FRM_RESP(sig->z_rho, y_rho, rho, RB_MH, RB_B_KEY_INF);
        FRM_RESP(sig->z_b, ra, rb, RB_MG, RB_B_SEL_ZB);
        FRM_RESP(sig->z_r, y_r, r_enc, k, RB_B_ENC_INF);
        FRM_RESP(sig->z_e3, y_e3, e3, l, RB_B_ENC_INF);
        FRM_RESP(sig->z_e4, y_e4, e4, l, RB_B_ENC_INF);
        #undef FRM_RESP
        if (rej) continue;
        for (int i = 0; i < RB_MH && !rej; i++) {
            poly_t t1, t2, sh;
            poly_mul(&t1, ch, &xi1[i], d, q);
            poly_mul(&t2, &ch_sq, &rho[i], d, q);
            poly_add(&sh, &t1, &t2, d, q);
            poly_add(&sig->z_acc[i], &xi0[i], &sh, d, q);
            if (poly_norm_inf(&sig->z_acc[i], d, q) > RB_B_ACC_INF) rej = 1;
        }
        if (rej) continue;
        for (int r = 0; r < B0 && !rej; r++) {
            if (r == pi0) poly_add(&sig->f0[r], &a0[r], ch, d, q);
            else          sig->f0[r] = a0[r];
            int64_t l2f = 0;
            for (int t = 0; t < d; t++) {
                int64_t fc = poly_centered(sig->f0[r].c[t], q);
                if (fc > RB_B_SEL_F || fc < -RB_B_SEL_F) { rej = 1; break; }
                l2f += fc * fc;
            }
            if (l2f > RB_B_SEL_FL2SQ) rej = 1;
        }
        for (int r = 0; r < B1 && !rej; r++) {
            if (r == pi1) poly_add(&sig->f1[r], &a1[r], ch, d, q);
            else          sig->f1[r] = a1[r];
            int64_t l2f = 0;
            for (int t = 0; t < d; t++) {
                int64_t fc = poly_centered(sig->f1[r].c[t], q);
                if (fc > RB_B_SEL_F || fc < -RB_B_SEL_F) { rej = 1; break; }
                l2f += fc * fc;
            }
            if (l2f > RB_B_SEL_FL2SQ) rej = 1;
        }
        if (!rej) built = 1;
    }
    free(va);
    free(vb);
    return built;
}

/* Defense 4: Active noise-inflating double-signer against RB-PLATRS.
 * Picks fresh e_tag (rb_link == 0), sets y_enc = 0, and inflates (r, e3, e4) inside
 * RB-PLATRS's verifier gates to produce a full signature passing rb_verify == 0. */
static int rb_active_noise_inflate_sign(rb_sig_t *sig, const rb_pp_t *rpp, const rb_ring_ctx_t *rc,
                                        const platrs_sk_t *sk, const platrs_pk_t *pk, int pi,
                                        const char *msg, const char *ev, rng_t *rng) {
    const int k = rpp->par.k, l = rpp->par.l, d = rpp->par.d, omega = rpp->par.omega;
    const int64_t q = rpp->par.q;
    const int B0 = rc->B0, B1 = rc->B1, alf = B0 + B1;
    const int pi0 = pi / B1, pi1 = pi % B1;

    mat_kl_t Aev, Aev_ntt;
    hash_ev_mat(&Aev, "RBPLATRS/H1/event", ev, k, l, d, q);
    mat_kl_to_ntt(&Aev_ntt, &Aev, k, l, d, q);

    /* Fresh random short e_tag so rb_link == 0 against honest signature */
    poly_t etag_alt[PLATRS_K_MAX];
    sample_uniform_small(etag_alt, k, d, rpp->par.eta, q, rng);
    mat_kl_mul_vec_l_ntt(&sig->tau, &Aev_ntt, &sk->s2, k, l, d, q);
    vec_add(sig->tau.v, sig->tau.v, etag_alt, k, d, q);

    /* Inflated encryption noise: ~100x larger than honest CBD_1 ternary! */
    poly_t r_sat[PLATRS_K_MAX], e3_sat[PLATRS_L_MAX], e4_sat[PLATRS_L_MAX];
    sample_uniform_range(r_sat, k, d, 200, q, rng);
    sample_uniform_range(e3_sat, l, d, 200, q, rng);
    sample_uniform_range(e4_sat, l, d, 250, q, rng);

    mat_kl_transpose_mul_ntt(&sig->c1, &rpp->B_ntt, (const vec_k_t *)r_sat, k, l, d, q);
    vec_add(sig->c1.v, sig->c1.v, e3_sat, l, d, q);
    mat_kl_transpose_mul_ntt(&sig->c2, &rpp->P_TA_ntt, (const vec_k_t *)r_sat, k, l, d, q);
    vec_add(sig->c2.v, sig->c2.v, e4_sat, l, d, q);
    vec_l_t enc_p2;
    mlwe_encode(&enc_p2, &pk->P2, &rpp->par);
    vec_add(sig->c2.v, sig->c2.v, enc_p2.v, l, d, q);

    poly_t rho[RB_MH], Hrho[2 * PLATRS_K_MAX];
    sample_uniform_small(rho, l, d, rpp->par.eta, q, rng);
    sample_chi(rho + l, 2 * k, d, rpp->par.eta, q, rng);
    commit_eval_ntt_fast(Hrho, &rpp->H_ntt, rho, d);
    for (int i = 0; i < k; i++) {
        poly_add(&sig->u_hat[i], &pk->P1.v[i], &Hrho[i], d, q);
        poly_add(&sig->u_hat[k + i], &pk->P2.v[i], &Hrho[k + i], d, q);
    }

    poly_t b0_vec[RB_B_MAX], b1_vec[RB_B_MAX];
    for (int r = 0; r < B0; r++) { poly_zero(&b0_vec[r], d); if (r == pi0) b0_vec[r].c[0] = 1; }
    for (int r = 0; r < B1; r++) { poly_zero(&b1_vec[r], d); if (r == pi1) b1_vec[r].c[0] = 1; }

    poly_t *va = (poly_t *)calloc((size_t)rc->cols_G, sizeof(poly_t));
    poly_t *vb = (poly_t *)calloc((size_t)rc->cols_G, sizeof(poly_t));
    int ok = 0;
    for (int att = 0; att < 64 && !ok; att++) {
        poly_t a0[RB_B_MAX], a1[RB_B_MAX], rb[RB_MG], ra[RB_MG];
        sample_zero_sum_sel_masks(a0, B0, d, q, rng);
        sample_zero_sum_sel_masks(a1, B1, d, q, rng);
        sample_uniform_small(rb, l, d, rpp->par.eta, q, rng);
        sample_chi(rb + l, k, d, rpp->par.eta, q, rng);
        sample_uniform_range(ra, RB_MG, d, RB_MASK_ZB, q, rng);
        for (int i = 0; i < RB_MG; i++) { va[i] = ra[i]; vb[i] = rb[i]; }
        for (int r = 0; r < B0; r++) {
            va[RB_MG + r] = a0[r]; vb[RB_MG + r] = b0_vec[r];
            poly_mul(&va[RB_MG + alf + r], &a0[r], &a0[r], d, q);
            poly_neg(&va[RB_MG + alf + r], &va[RB_MG + alf + r], d, q);
            if (r == pi0) poly_neg(&vb[RB_MG + alf + r], &a0[r], d, q);
            else          vb[RB_MG + alf + r] = a0[r];
        }
        for (int r = 0; r < B1; r++) {
            va[RB_MG + B0 + r] = a1[r]; vb[RB_MG + B0 + r] = b1_vec[r];
            poly_mul(&va[RB_MG + alf + B0 + r], &a1[r], &a1[r], d, q);
            poly_neg(&va[RB_MG + alf + B0 + r], &va[RB_MG + alf + B0 + r], d, q);
            if (r == pi1) poly_neg(&vb[RB_MG + alf + B0 + r], &a1[r], d, q);
            else          vb[RB_MG + alf + B0 + r] = a1[r];
        }
        poly_t A_bin[PLATRS_K_MAX];
        commit_eval_ntt_fast(A_bin, &rc->G_ntt, va, d);
        commit_eval_ntt_fast(sig->B_bin, &rc->G_ntt, vb, d);

        poly_t U0[2 * PLATRS_K_MAX], U1_a[2 * PLATRS_K_MAX], U1_b[2 * PLATRS_K_MAX], E0[2 * PLATRS_K_MAX];
        rb_bilinear_accum(U0, rc, a0, a1, k, d);
        rb_bilinear_accum(U1_a, rc, a0, b1_vec, k, d);
        rb_bilinear_accum(U1_b, rc, b0_vec, a1, k, d);
        vec_add(U1_a, U1_a, U1_b, 2 * k, d, q);
        poly_t xi0[RB_MH], xi1[RB_MH], Hxi0[2 * PLATRS_K_MAX], Hxi1[2 * PLATRS_K_MAX];
        sample_uniform_range(xi0, RB_MH, d, RB_MASK_ACC, q, rng);
        sample_uniform_small(xi1, l, d, rpp->par.eta, q, rng);
        sample_chi(xi1 + l, 2 * k, d, rpp->par.eta, q, rng);
        commit_eval_ntt_fast(Hxi0, &rpp->H_ntt, xi0, d);
        commit_eval_ntt_fast(Hxi1, &rpp->H_ntt, xi1, d);
        vec_add(E0, U0, Hxi0, 2 * k, d, q);
        vec_add(sig->E1, U1_a, Hxi1, 2 * k, d, q);

        /* Adversary sets y_r = 0, y_e3 = 0, y_e4 = 0 so z_enc = c * w_sat directly */
        poly_t y_s1[PLATRS_L_MAX], y_e1[PLATRS_K_MAX], y_s2[PLATRS_L_MAX], y_e2[PLATRS_K_MAX];
        poly_t y_etag[PLATRS_K_MAX], y_rho[RB_MH];
        sample_uniform_range(y_s1, l, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_e1, k, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_s2, l, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_e2, k, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_etag, k, d, RB_MASK_KEY, q, rng);
        sample_uniform_range(y_rho, RB_MH, d, RB_MASK_KEY, q, rng);

        poly_t Hy_rho[2 * PLATRS_K_MAX], T_u1[PLATRS_K_MAX], T_u2[PLATRS_K_MAX], T_tag[PLATRS_K_MAX];
        poly_t T_c1[PLATRS_L_MAX], T_c2[PLATRS_L_MAX];
        commit_eval_ntt_fast(Hy_rho, &rpp->H_ntt, y_rho, d);
        vec_k_t kv, kv2;
        mat_kl_mul_vec_l_ntt(&kv, &rpp->A_ntt, (const vec_l_t *)y_s1, k, l, d, q);
        vec_add(kv.v, kv.v, y_e1, k, d, q);
        vec_add(T_u1, kv.v, Hy_rho, k, d, q);
        mat_kl_mul_vec_l_ntt(&kv2, &rpp->B_ntt, (const vec_l_t *)y_s2, k, l, d, q);
        vec_add(kv2.v, kv2.v, y_e2, k, d, q);
        vec_add(T_u2, kv2.v, Hy_rho + k, k, d, q);
        mat_kl_mul_vec_l_ntt(&kv, &Aev_ntt, (const vec_l_t *)y_s2, k, l, d, q);
        vec_add(T_tag, kv.v, y_etag, k, d, q);
        for (int i = 0; i < l; i++) poly_zero(&T_c1[i], d);
        vec_l_t enc_y2;
        mlwe_encode(&enc_y2, &kv2, &rpp->par);
        for (int i = 0; i < l; i++) T_c2[i] = enc_y2.v[i];

        transcript_t tr;
        rb_absorb_all(&tr, msg, ev, rpp, rc, &sig->tau, &sig->c1, &sig->c2,
                      sig->u_hat, E0, sig->E1, sig->B_bin, A_bin,
                      T_u1, T_u2, T_tag, T_c1, T_c2);
        if (!rb_challenge_unit(&sig->c_chal, &tr, d, q, omega)) continue;
        const poly_t *ch = &sig->c_chal;

        poly_t tmp, ch_sq;
        poly_mul(&ch_sq, ch, ch, d, q);
        int rej = 0;
        #define INF_RESP(zarr, yarr, warr, len, bnd) \
            for (int ii = 0; ii < (len) && !rej; ii++) { \
                poly_mul(&tmp, ch, &(warr)[ii], d, q); \
                poly_add(&(zarr)[ii], &(yarr)[ii], &tmp, d, q); \
                if (poly_norm_inf(&(zarr)[ii], d, q) > (bnd)) rej = 1; \
            }
        INF_RESP(sig->z_s1, y_s1, sk->s1.v, l, RB_B_KEY_INF);
        INF_RESP(sig->z_e1, y_e1, sk->e1.v, k, RB_B_KEY_INF);
        INF_RESP(sig->z_s2, y_s2, sk->s2.v, l, RB_B_KEY_INF);
        INF_RESP(sig->z_e2, y_e2, sk->e2.v, k, RB_B_KEY_INF);
        INF_RESP(sig->z_etag, y_etag, etag_alt, k, RB_B_KEY_INF);
        INF_RESP(sig->z_rho, y_rho, rho, RB_MH, RB_B_KEY_INF);
        INF_RESP(sig->z_b, ra, rb, RB_MG, RB_B_SEL_ZB);
        #undef INF_RESP
        if (rej) continue;
        int64_t l2_re3 = 0;
        for (int i = 0; i < k && !rej; i++) {
            poly_mul(&sig->z_r[i], ch, &r_sat[i], d, q);
            for (int t = 0; t < d; t++) {
                int64_t zc = poly_centered(sig->z_r[i].c[t], q);
                if (llabs(zc) > RB_B_ENC_INF) { rej = 1; break; }
                l2_re3 += zc * zc;
            }
        }
        for (int i = 0; i < l && !rej; i++) {
            poly_mul(&sig->z_e3[i], ch, &e3_sat[i], d, q);
            for (int t = 0; t < d; t++) {
                int64_t zc = poly_centered(sig->z_e3[i].c[t], q);
                if (llabs(zc) > RB_B_ENC_INF) { rej = 1; break; }
                l2_re3 += zc * zc;
            }
        }
        if (l2_re3 > RB_B_ENC_L2SQ) rej = 1;
        for (int i = 0; i < l && !rej; i++) {
            poly_mul(&sig->z_e4[i], ch, &e4_sat[i], d, q);
            if (poly_norm_inf(&sig->z_e4[i], d, q) > RB_B_ENC_INF) rej = 1;
        }
        if (rej) continue;
        for (int i = 0; i < RB_MH && !rej; i++) {
            poly_t t1, t2, sh;
            poly_mul(&t1, ch, &xi1[i], d, q);
            poly_mul(&t2, &ch_sq, &rho[i], d, q);
            poly_add(&sh, &t1, &t2, d, q);
            poly_add(&sig->z_acc[i], &xi0[i], &sh, d, q);
            if (poly_norm_inf(&sig->z_acc[i], d, q) > RB_B_ACC_INF) rej = 1;
        }
        if (rej) continue;
        for (int r = 0; r < B0 && !rej; r++) {
            if (r == pi0) poly_add(&sig->f0[r], &a0[r], ch, d, q);
            else          sig->f0[r] = a0[r];
            int64_t l2f = 0;
            for (int t = 0; t < d; t++) {
                int64_t fc = poly_centered(sig->f0[r].c[t], q);
                if (llabs(fc) > RB_B_SEL_F) { rej = 1; break; }
                l2f += fc * fc;
            }
            if (l2f > RB_B_SEL_FL2SQ) rej = 1;
        }
        for (int r = 0; r < B1 && !rej; r++) {
            if (r == pi1) poly_add(&sig->f1[r], &a1[r], ch, d, q);
            else          sig->f1[r] = a1[r];
            int64_t l2f = 0;
            for (int t = 0; t < d; t++) {
                int64_t fc = poly_centered(sig->f1[r].c[t], q);
                if (llabs(fc) > RB_B_SEL_F) { rej = 1; break; }
                l2f += fc * fc;
            }
            if (l2f > RB_B_SEL_FL2SQ) rej = 1;
        }
        if (!rej) ok = 1;
    }
    free(va);
    free(vb);
    return ok;
}

/* =========================================================================
 * Main Evaluation Driver
 * ========================================================================= */
int main(int argc, char **argv) {
    const char *json_path = (argc > 1) ? argv[1] : "benchmark_results.json";
    const int TRIALS = 500;
    const int N_ATK = 16;

    platrs_params_t pf = PLATRS_SET_III;
    platrs_params_finalize(&pf);

    uint8_t master_seed[32];
    for (int i = 0; i < 32; i++) master_seed[i] = (uint8_t)(0x31 + 7 * i);
    rng_t rng;
    rng_seed(&rng, master_seed, 32);

    platrs_pp_t pp;
    platrs_setup(&pp, &pf, &rng);

    platrs2_ctx_t p2ctx;
    platrs2_init(&p2ctx, &pf);
    platrs2_resize(&p2ctx, N_ATK);
    platrs2_set_profile(&p2ctx, L2_ROW_ALL);

    platrs_pk_t *ring_atk = (platrs_pk_t *)calloc((size_t)N_ATK, sizeof(platrs_pk_t));
    platrs_sk_t *sks_atk  = (platrs_sk_t *)calloc((size_t)N_ATK, sizeof(platrs_sk_t));
    for (int i = 0; i < N_ATK; i++) platrs_keygen(&ring_atk[i], &sks_atk[i], &pp, &rng);

    fprintf(stderr, "[1/3] Running %d seeded baseline & local-model evaluation trials...\n", TRIALS);

    /* ---- ATK-1: Documented PLATRS2_ENOBIND Stub & Local Alg. 2 Model Outsider Check ---- */
    int atk1_enobind_stub = 0, atk1_alg2_model_outsider_accept = 0, atk1_alg2_model_judge_acquit = 0;
    {
        /* Single deterministic check confirming documented PLATRS2_ENOBIND (-4) return code */
        platrs2_sig_t hs;
        platrs2_sig_alloc(&hs, &p2ctx);
        if (platrs2_sign(&p2ctx, &hs, &pp, &sks_atk[0], &ring_atk[0],
                         "honest-tx", "ev-atk1", ring_atk, N_ATK, &rng, NULL) == 0) {
            if (platrs2_verify(&p2ctx, &hs, &pp, "honest-tx", "ev-atk1", ring_atk, N_ATK) == PLATRS2_ENOBIND)
                atk1_enobind_stub = 1;
        }
        platrs2_sig_free(&hs);
    }
    for (int t = 0; t < TRIALS; t++) {
        int acq = 0;
        if (alg2_outsider_forge_and_verify(&pp, &pf, ring_atk, N_ATK, &p2ctx, &rng, &acq))
            atk1_alg2_model_outsider_accept++;
        if (acq) atk1_alg2_model_judge_acquit++;
    }

    /* ---- ATK-2: Full Fiat-Shamir Non-Binary Selector Acceptance in Unmodified PLATRS ---- */
    int atk2_full_fs_nonbinary_accept = 0;
    int64_t atk2_max_lo_obs = 0;
    for (int t = 0; t < TRIALS; t++) {
        int signer = t % N_ATK;
        int64_t b_bad = 2 + (t % 5); /* non-binary digit in {2,3,4,5,6} */
        const char *msg2 = "tx-nonbin-sel";
        char ev2[32];
        snprintf(ev2, sizeof ev2, "ev-sel-%d", t);

        platrs2_sig_t s_nb;
        platrs2_sig_alloc(&s_nb, &p2ctx);
        mat_kl_t Aev;
        hash_ev_mat(&Aev, "PLATRS2/H1/event", ev2, pf.k, pf.l, pf.d, pf.q);
        lin2_set_matrices(&p2ctx.lin, pp.A.m, pp.B.m, Aev.m, pp.P_TA.m);

        poly_t etag[PLATRS_K_MAX], rr[PLATRS_K_MAX], e3[PLATRS_L_MAX], e4[PLATRS_L_MAX];
        poly_t tenc[PLATRS_L_MAX], etenc[PLATRS_L_MAX];
        keyed_etag(etag, pf.k, sks_atk[signer].s2.v, pf.l, ev2, pf.d, pf.q, pf.eta);
        mat_kl_mul_vec_l(&s_nb.tau, &Aev, &sks_atk[signer].s2, pf.k, pf.l, pf.d, pf.q);
        vec_add(s_nb.tau.v, s_nb.tau.v, etag, pf.k, pf.d, pf.q);

        sample_uniform_small(rr, pf.k, pf.d, pf.eta, pf.q, &rng);
        sample_chi(e3, pf.l, pf.d, pf.eta, pf.q, &rng);
        sample_chi(e4, pf.l, pf.d, pf.eta, pf.q, &rng);
        mat_kl_transpose_mul(&s_nb.c1, &pp.B, (const vec_k_t *)rr, pf.k, pf.l, pf.d, pf.q);
        vec_add(s_nb.c1.v, s_nb.c1.v, e3, pf.l, pf.d, pf.q);
        mat_kl_transpose_mul(&s_nb.c2, &pp.P_TA, (const vec_k_t *)rr, pf.k, pf.l, pf.d, pf.q);
        vec_add(s_nb.c2.v, s_nb.c2.v, e4, pf.l, pf.d, pf.q);
        vec_l_t enc_s;
        mlwe_encode(&enc_s, &ring_atk[signer].P2, &pf);
        split_enc(tenc, etenc, &enc_s, pf.l, pf.d, pf.q, pf.p);
        vec_add(s_nb.c2.v, s_nb.c2.v, enc_s.v, pf.l, pf.d, pf.q);

        poly_t *w = (poly_t *)calloc((size_t)p2ctx.lin.dim_w, sizeof(poly_t));
        poly_t *y = (poly_t *)calloc((size_t)p2ctx.lin.dim_w, sizeof(poly_t));
        sel_witness_t *ws = (sel_witness_t *)calloc(1, sizeof(sel_witness_t));
        for (int i = 0; i < pf.l; i++) {
            w[p2ctx.lin.off[L2_S1] + i] = sks_atk[signer].s1.v[i];
            w[p2ctx.lin.off[L2_S2] + i] = sks_atk[signer].s2.v[i];
            w[p2ctx.lin.off[L2_E3] + i] = e3[i];
            w[p2ctx.lin.off[L2_E4] + i] = e4[i];
            w[p2ctx.lin.off[L2_T]  + i] = tenc[i];
            w[p2ctx.lin.off[L2_ET] + i] = etenc[i];
        }
        for (int i = 0; i < pf.k; i++) {
            w[p2ctx.lin.off[L2_E1] + i] = sks_atk[signer].e1.v[i];
            w[p2ctx.lin.off[L2_E2] + i] = sks_atk[signer].e2.v[i];
            w[p2ctx.lin.off[L2_ETAG] + i] = etag[i];
            w[p2ctx.lin.off[L2_R] + i] = rr[i];
        }
        int digits[SEL_KAPPA_MAX] = {0};
        sel_digits(signer, p2ctx.kappa, p2ctx.beta, digits);
        poly_t xx_used;
        poly_zero(&xx_used, pf.d);
        for (int a = 0; a < 32; a++) {
            for (int i = 0; i < p2ctx.lin.dim_w; i++)
                sample_uniform_range(&y[i], 1, pf.d, pf.beta_zk, pf.q, &rng);
            lin2_eval(s_nb.T, &p2ctx.lin, y);
            /* Commit B_hi BEFORE Fiat-Shamir hash H_3! */
            sel_commit(&p2ctx.sel, ws, digits, &rng);
            transcript_t tr;
            tr_init(&tr, "PLATRS2/v2");
            tr_absorb(&tr, msg2, strlen(msg2));
            tr_absorb(&tr, ev2, strlen(ev2));
            for (int i = 0; i < pf.k; i++) tr_absorb_poly(&tr, &s_nb.tau.v[i], pf.d, pf.q);
            for (int i = 0; i < pf.l; i++) tr_absorb_poly(&tr, &s_nb.c1.v[i], pf.d, pf.q);
            for (int i = 0; i < pf.l; i++) tr_absorb_poly(&tr, &s_nb.c2.v[i], pf.d, pf.q);
            for (int i = 0; i < p2ctx.lin.dim_u; i++) tr_absorb_poly(&tr, &s_nb.T[i], pf.d, pf.q);
            sel_absorb(&tr, &p2ctx.sel, ws);
            poly_t ch, xx, tmp;
            sparse_chal_platrs(&ch, &tr, pf.d, pf.q, pf.omega);
            tr_challenge_poly(&tr, &xx, pf.d, pf.q, 1);
            for (int i = 0; i < p2ctx.lin.dim_w; i++) {
                poly_mul(&tmp, &ch, &w[i], pf.d, pf.q);
                poly_add(&s_nb.z[i], &y[i], &tmp, pf.d, pf.q);
            }
            if (lin2_norm(&p2ctx.lin, s_nb.z) <= pf.beta_zk + pf.product_bound) {
                /* Answer selection layer using NON-BINARY digits b_{j,1} = b_bad in {2..6}! */
                for (int i = 0; i < p2ctx.sel.nhat; i++) s_nb.pf->B_hi[i] = ws->B_hi[i];
                sample_uniform_range(s_nb.pf->zb, p2ctx.sel.nhat + p2ctx.sel.khat, pf.d, 1024, pf.q, &rng);
                for (int j = 0; j < p2ctx.sel.kappa; j++) {
                    poly_t mask_a, bpoly;
                    sample_uniform_range(&mask_a, 1, pf.d, 500, pf.q, &rng);
                    poly_zero(&bpoly, pf.d);
                    bpoly.c[0] = b_bad;
                    poly_mul(&tmp, &xx, &bpoly, pf.d, pf.q);
                    poly_add(&s_nb.pf->f[j][1], &mask_a, &tmp, pf.d, pf.q);
                    poly_sub(&s_nb.pf->f[j][0], &xx, &s_nb.pf->f[j][1], pf.d, pf.q);
                    for (int r = 0; r < 2; r++) {
                        poly_sub(&tmp, &xx, &s_nb.pf->f[j][r], pf.d, pf.q);
                        poly_mul(&s_nb.pf->g[j][r], &s_nb.pf->f[j][r], &tmp, pf.d, pf.q);
                    }
                }
                xx_used = xx;
                break;
            }
        }
        int64_t mlo = 0;
        sel_open(&p2ctx.sel, s_nb.pf, &xx_used, (int64_t)1 << (p2ctx.sel.KA - 1), &mlo);
        /* Verify through unmodified full Fiat-Shamir platrs2_verify_at AND platrs2_verify selection gates */
        if (platrs2_verify_at(&p2ctx, &s_nb, &pp, msg2, ev2, ring_atk, N_ATK, signer) == 0 &&
            platrs2_verify(&p2ctx, &s_nb, &pp, msg2, ev2, ring_atk, N_ATK) == PLATRS2_ENOBIND) {
            atk2_full_fs_nonbinary_accept++;
            if (mlo > atk2_max_lo_obs) atk2_max_lo_obs = mlo;
        }
        free(w); free(y); free(ws);
        platrs2_sig_free(&s_nb);
    }

    /* ---- ATK-3: Unmodified lin2.c (L2_T/L2_ET) Link_hon Opening Mismatch ---- */
    int atk3_verify_ok = 0, atk3_link_ok = 0, atk3_framed_victim = 0, atk3_judge_acquit = 0;
    for (int t = 0; t < TRIALS; t++) {
        int attacker = t % N_ATK;
        int victim = (attacker + 5) % N_ATK;
        char ev_buf[32];
        snprintf(ev_buf, sizeof ev_buf, "ev-frame-%d", t);
        const char *msg1 = "tx-legit", *msg2 = "tx-framed";

        platrs2_sig_t s1, s2;
        platrs2_sig_alloc(&s1, &p2ctx);
        platrs2_sig_alloc(&s2, &p2ctx);
        platrs2_sign(&p2ctx, &s1, &pp, &sks_atk[attacker], &ring_atk[attacker],
                     msg1, ev_buf, ring_atk, N_ATK, &rng, NULL);

        mat_kl_t Aev;
        hash_ev_mat(&Aev, "PLATRS2/H1/event", ev_buf, pf.k, pf.l, pf.d, pf.q);
        lin2_set_matrices(&p2ctx.lin, pp.A.m, pp.B.m, Aev.m, pp.P_TA.m);

        poly_t etag[PLATRS_K_MAX], rr[PLATRS_K_MAX], e3[PLATRS_L_MAX], e4[PLATRS_L_MAX];
        poly_t tenc[PLATRS_L_MAX], etenc[PLATRS_L_MAX];
        keyed_etag(etag, pf.k, sks_atk[attacker].s2.v, pf.l, ev_buf, pf.d, pf.q, pf.eta);
        mat_kl_mul_vec_l(&s2.tau, &Aev, &sks_atk[attacker].s2, pf.k, pf.l, pf.d, pf.q);
        vec_add(s2.tau.v, s2.tau.v, etag, pf.k, pf.d, pf.q);

        sample_uniform_small(rr, pf.k, pf.d, pf.eta, pf.q, &rng);
        sample_chi(e3, pf.l, pf.d, pf.eta, pf.q, &rng);
        sample_chi(e4, pf.l, pf.d, pf.eta, pf.q, &rng);
        mat_kl_transpose_mul(&s2.c1, &pp.B, (const vec_k_t *)rr, pf.k, pf.l, pf.d, pf.q);
        vec_add(s2.c1.v, s2.c1.v, e3, pf.l, pf.d, pf.q);
        mat_kl_transpose_mul(&s2.c2, &pp.P_TA, (const vec_k_t *)rr, pf.k, pf.l, pf.d, pf.q);
        vec_add(s2.c2.v, s2.c2.v, e4, pf.l, pf.d, pf.q);

        vec_l_t enc_vic;
        mlwe_encode(&enc_vic, &ring_atk[victim].P2, &pf);
        split_enc(tenc, etenc, &enc_vic, pf.l, pf.d, pf.q, pf.p);
        vec_add(s2.c2.v, s2.c2.v, enc_vic.v, pf.l, pf.d, pf.q);

        poly_t *w = (poly_t *)calloc((size_t)p2ctx.lin.dim_w, sizeof(poly_t));
        poly_t *y = (poly_t *)calloc((size_t)p2ctx.lin.dim_w, sizeof(poly_t));
        sel_witness_t *ws = (sel_witness_t *)calloc(1, sizeof(sel_witness_t));
        for (int i = 0; i < pf.l; i++) {
            w[p2ctx.lin.off[L2_S1] + i] = sks_atk[attacker].s1.v[i];
            w[p2ctx.lin.off[L2_S2] + i] = sks_atk[attacker].s2.v[i];
            w[p2ctx.lin.off[L2_E3] + i] = e3[i];
            w[p2ctx.lin.off[L2_E4] + i] = e4[i];
            w[p2ctx.lin.off[L2_T]  + i] = tenc[i];
            w[p2ctx.lin.off[L2_ET] + i] = etenc[i];
        }
        for (int i = 0; i < pf.k; i++) {
            w[p2ctx.lin.off[L2_E1] + i] = sks_atk[attacker].e1.v[i];
            w[p2ctx.lin.off[L2_E2] + i] = sks_atk[attacker].e2.v[i];
            w[p2ctx.lin.off[L2_ETAG] + i] = etag[i];
            w[p2ctx.lin.off[L2_R] + i] = rr[i];
        }
        int digits[SEL_KAPPA_MAX];
        sel_digits(attacker, p2ctx.kappa, p2ctx.beta, digits);
        for (int a = 0; a < 32; a++) {
            for (int i = 0; i < p2ctx.lin.dim_w; i++)
                sample_uniform_range(&y[i], 1, pf.d, pf.beta_zk, pf.q, &rng);
            lin2_eval(s2.T, &p2ctx.lin, y);
            sel_commit(&p2ctx.sel, ws, digits, &rng);
            transcript_t tr;
            tr_init(&tr, "PLATRS2/v2");
            tr_absorb(&tr, msg2, strlen(msg2));
            tr_absorb(&tr, ev_buf, strlen(ev_buf));
            for (int i = 0; i < pf.k; i++) tr_absorb_poly(&tr, &s2.tau.v[i], pf.d, pf.q);
            for (int i = 0; i < pf.l; i++) tr_absorb_poly(&tr, &s2.c1.v[i], pf.d, pf.q);
            for (int i = 0; i < pf.l; i++) tr_absorb_poly(&tr, &s2.c2.v[i], pf.d, pf.q);
            for (int i = 0; i < p2ctx.lin.dim_u; i++) tr_absorb_poly(&tr, &s2.T[i], pf.d, pf.q);
            sel_absorb(&tr, &p2ctx.sel, ws);
            poly_t ch, xx, tmp;
            sparse_chal_platrs(&ch, &tr, pf.d, pf.q, pf.omega);
            tr_challenge_poly(&tr, &xx, pf.d, pf.q, 1);
            for (int i = 0; i < p2ctx.lin.dim_w; i++) {
                poly_mul(&tmp, &ch, &w[i], pf.d, pf.q);
                poly_add(&s2.z[i], &y[i], &tmp, pf.d, pf.q);
            }
            if (lin2_norm(&p2ctx.lin, s2.z) <= pf.beta_zk + pf.product_bound) {
                sel_respond(s2.pf, &p2ctx.sel, ws, &xx);
                break;
            }
        }
        int v1 = (platrs2_verify_at(&p2ctx, &s1, &pp, msg1, ev_buf, ring_atk, N_ATK, attacker) == 0);
        int v2 = (platrs2_verify_at(&p2ctx, &s2, &pp, msg2, ev_buf, ring_atk, N_ATK, attacker) == 0);
        int lnk = platrs2_link(&p2ctx, &s1, &s2);
        vec_k_t rec1, rec2;
        platrs2_open(&p2ctx, &pp, &s1, &rec1);
        platrs2_open(&p2ctx, &pp, &s2, &rec2);
        int j_idx = -99;
        int j_rc = platrs2_judge(&p2ctx, &pp, &s2, msg2, ev_buf, ring_atk, N_ATK, &j_idx);

        int match_att = 1, match_vic = 1;
        for (int j = 0; j < pf.k; j++)
            for (int c = 0; c < pf.d; c++) {
                int64_t d1 = poly_centered(rec1.v[j].c[c] - ring_atk[attacker].P2.v[j].c[c], pf.q);
                int64_t d2 = poly_centered(rec2.v[j].c[c] - ring_atk[victim].P2.v[j].c[c], pf.q);
                if (llabs(d1) > pf.beta_trace) match_att = 0;
                if (llabs(d2) > pf.beta_trace) match_vic = 0;
            }
        if (v1 && v2) atk3_verify_ok++;
        if (lnk == 1) atk3_link_ok++;
        if (v1 && v2 && lnk == 1 && match_att && match_vic) atk3_framed_victim++;
        if (j_rc == 1 && j_idx == -1) atk3_judge_acquit++;

        free(w); free(y); free(ws);
        platrs2_sig_free(&s1);
        platrs2_sig_free(&s2);
    }

    /* ---- ATK-4: Tier-2 Retrospective Dispute Attribution Evasion (Judge = acquit) ---- */
    int atk4_c11_evade = 0, atk4_paper500_evade = 0;
    double atk4_paper500_res_sum = 0.0;
    int64_t atk4_paper500_min_res = 999999999LL;
    for (int t = 0; t < TRIALS; t++) {
        int attacker = t % N_ATK;
        const char *ev_buf = "ev-double-spend";
        const char *msg_h = "honest-spend", *msg_e = "evade-spend";

        platrs2_sig_t sh, se;
        platrs2_sig_alloc(&sh, &p2ctx);
        platrs2_sig_alloc(&se, &p2ctx);
        platrs2_sign(&p2ctx, &sh, &pp, &sks_atk[attacker], &ring_atk[attacker],
                     msg_h, ev_buf, ring_atk, N_ATK, &rng, NULL);

        /* (4a) Unmodified C11: fresh short etag + inflate e4[0].c[0] by beta_trace + 800 = 1851 */
        mat_kl_t Aev;
        hash_ev_mat(&Aev, "PLATRS2/H1/event", ev_buf, pf.k, pf.l, pf.d, pf.q);
        lin2_set_matrices(&p2ctx.lin, pp.A.m, pp.B.m, Aev.m, pp.P_TA.m);

        poly_t etag_alt[PLATRS_K_MAX], rr[PLATRS_K_MAX], e3[PLATRS_L_MAX], e4[PLATRS_L_MAX];
        poly_t tenc[PLATRS_L_MAX], etenc[PLATRS_L_MAX];
        sample_uniform_small(etag_alt, pf.k, pf.d, pf.eta, pf.q, &rng);
        mat_kl_mul_vec_l(&se.tau, &Aev, &sks_atk[attacker].s2, pf.k, pf.l, pf.d, pf.q);
        vec_add(se.tau.v, se.tau.v, etag_alt, pf.k, pf.d, pf.q);

        sample_uniform_small(rr, pf.k, pf.d, pf.eta, pf.q, &rng);
        sample_chi(e3, pf.l, pf.d, pf.eta, pf.q, &rng);
        sample_chi(e4, pf.l, pf.d, pf.eta, pf.q, &rng);
        e4[0].c[0] = (e4[0].c[0] + pf.beta_trace + 800) % pf.q;

        mat_kl_transpose_mul(&se.c1, &pp.B, (const vec_k_t *)rr, pf.k, pf.l, pf.d, pf.q);
        vec_add(se.c1.v, se.c1.v, e3, pf.l, pf.d, pf.q);
        mat_kl_transpose_mul(&se.c2, &pp.P_TA, (const vec_k_t *)rr, pf.k, pf.l, pf.d, pf.q);
        vec_add(se.c2.v, se.c2.v, e4, pf.l, pf.d, pf.q);
        vec_l_t enc_own;
        mlwe_encode(&enc_own, &ring_atk[attacker].P2, &pf);
        split_enc(tenc, etenc, &enc_own, pf.l, pf.d, pf.q, pf.p);
        vec_add(se.c2.v, se.c2.v, enc_own.v, pf.l, pf.d, pf.q);

        poly_t *w = (poly_t *)calloc((size_t)p2ctx.lin.dim_w, sizeof(poly_t));
        poly_t *y = (poly_t *)calloc((size_t)p2ctx.lin.dim_w, sizeof(poly_t));
        sel_witness_t *ws = (sel_witness_t *)calloc(1, sizeof(sel_witness_t));
        for (int i = 0; i < pf.l; i++) {
            w[p2ctx.lin.off[L2_S1] + i] = sks_atk[attacker].s1.v[i];
            w[p2ctx.lin.off[L2_S2] + i] = sks_atk[attacker].s2.v[i];
            w[p2ctx.lin.off[L2_E3] + i] = e3[i];
            w[p2ctx.lin.off[L2_E4] + i] = e4[i];
            w[p2ctx.lin.off[L2_T]  + i] = tenc[i];
            w[p2ctx.lin.off[L2_ET] + i] = etenc[i];
        }
        for (int i = 0; i < pf.k; i++) {
            w[p2ctx.lin.off[L2_E1] + i] = sks_atk[attacker].e1.v[i];
            w[p2ctx.lin.off[L2_E2] + i] = sks_atk[attacker].e2.v[i];
            w[p2ctx.lin.off[L2_ETAG] + i] = etag_alt[i];
            w[p2ctx.lin.off[L2_R] + i] = rr[i];
        }
        int digits[SEL_KAPPA_MAX];
        sel_digits(attacker, p2ctx.kappa, p2ctx.beta, digits);
        for (int a = 0; a < 32; a++) {
            for (int i = 0; i < p2ctx.lin.dim_w; i++)
                sample_uniform_range(&y[i], 1, pf.d, pf.beta_zk, pf.q, &rng);
            lin2_eval(se.T, &p2ctx.lin, y);
            sel_commit(&p2ctx.sel, ws, digits, &rng);
            transcript_t tr;
            tr_init(&tr, "PLATRS2/v2");
            tr_absorb(&tr, msg_e, strlen(msg_e));
            tr_absorb(&tr, ev_buf, strlen(ev_buf));
            for (int i = 0; i < pf.k; i++) tr_absorb_poly(&tr, &se.tau.v[i], pf.d, pf.q);
            for (int i = 0; i < pf.l; i++) tr_absorb_poly(&tr, &se.c1.v[i], pf.d, pf.q);
            for (int i = 0; i < pf.l; i++) tr_absorb_poly(&tr, &se.c2.v[i], pf.d, pf.q);
            for (int i = 0; i < p2ctx.lin.dim_u; i++) tr_absorb_poly(&tr, &se.T[i], pf.d, pf.q);
            sel_absorb(&tr, &p2ctx.sel, ws);
            poly_t ch, xx, tmp;
            sparse_chal_platrs(&ch, &tr, pf.d, pf.q, pf.omega);
            tr_challenge_poly(&tr, &xx, pf.d, pf.q, 1);
            for (int i = 0; i < p2ctx.lin.dim_w; i++) {
                poly_mul(&tmp, &ch, &w[i], pf.d, pf.q);
                poly_add(&se.z[i], &y[i], &tmp, pf.d, pf.q);
            }
            if (lin2_norm(&p2ctx.lin, se.z) <= pf.beta_zk + pf.product_bound) {
                sel_respond(se.pf, &p2ctx.sel, ws, &xx);
                break;
            }
        }
        int ver_ok = (platrs2_verify_at(&p2ctx, &se, &pp, msg_e, ev_buf, ring_atk, N_ATK, attacker) == 0);
        int lnk = platrs2_link(&p2ctx, &sh, &se);
        int j_idx = -99;
        int j_rc = platrs2_judge(&p2ctx, &pp, &se, msg_e, ev_buf, ring_atk, N_ATK, &j_idx);
        if (ver_ok && lnk == 0 && j_rc == 1 && j_idx == -1) atk4_c11_evade++;

        free(w); free(y); free(ws);
        platrs2_sig_free(&sh);
        platrs2_sig_free(&se);

        /* (4b) Full local Algorithm 1-2 verification at B = 500, beta_trace = 1296 */
        int64_t max_res = 0;
        if (alg2_b500_noise_evade_full(&pp, &pf, ring_atk, &sks_atk[attacker],
                                       attacker, N_ATK, &p2ctx, &rng, &max_res)) {
            atk4_paper500_evade++;
        }
        atk4_paper500_res_sum += (double)max_res;
        if (max_res < atk4_paper500_min_res) atk4_paper500_min_res = max_res;
    }

    /* ---- ATK-5: Appendix B-G Proposition 22 R_q-Division Norm Blowup Counterexample ---- */
    poly_t c_star_w20, c_prime_w20, one_plus_x, inv_1px, prod_chk;
    poly_zero(&c_star_w20, pf.d);
    poly_zero(&c_prime_w20, pf.d);
    c_star_w20.c[0] = 1;
    c_prime_w20.c[1] = pf.q - 1; /* -X */
    for (int m = 2; m <= 20; m++) {
        c_star_w20.c[m] = 1;
        c_prime_w20.c[m] = 1;
    }
    int w20_both_units = (poly_is_unit_ntt(&c_star_w20, pf.d) && poly_is_unit_ntt(&c_prime_w20, pf.d));
    poly_sub(&one_plus_x, &c_star_w20, &c_prime_w20, pf.d, pf.q);
    int inv_ok = poly_inv_ntt(&inv_1px, &one_plus_x, pf.d, pf.q);
    poly_mul(&prod_chk, &one_plus_x, &inv_1px, pf.d, pf.q);
    int64_t exact_1px_norm = poly_norm_inf(&inv_1px, pf.d, pf.q);
    int exact_1px_is_one = (w20_both_units && prod_chk.c[0] == 1);
    for (int i = 1; i < pf.d; i++) if (prod_chk.c[i] != 0) exact_1px_is_one = 0;

    int atk5_unit_pairs = 0, atk5_nonunit_pairs = 0, atk5_prop22_violated = 0;
    double atk5_quot_norm_sum = 0.0;
    for (int t = 0; t < TRIALS; t++) {
        poly_t c1_r, c2_r, dc, dc_inv, dz, w_quot;
        transcript_t tr1, tr2;
        tr_init(&tr1, "PROP22/A"); tr_absorb_u64(&tr1, (uint64_t)t);
        tr_init(&tr2, "PROP22/B"); tr_absorb_u64(&tr2, (uint64_t)(t + 99999));
        sparse_chal_platrs(&c1_r, &tr1, pf.d, pf.q, pf.omega);
        sparse_chal_platrs(&c2_r, &tr2, pf.d, pf.q, pf.omega);
        poly_sub(&dc, &c1_r, &c2_r, pf.d, pf.q);
        sample_uniform_range(&dz, 1, pf.d, 500, pf.q, &rng); /* ||z - z'||_inf <= 500 <= 2B = 1000 */
        if (poly_inv_ntt(&dc_inv, &dc, pf.d, pf.q)) {
            atk5_unit_pairs++;
            poly_mul(&w_quot, &dc_inv, &dz, pf.d, pf.q);
            int64_t qn = poly_norm_inf(&w_quot, pf.d, pf.q);
            atk5_quot_norm_sum += (double)qn;
            if (qn > 1000) atk5_prop22_violated++;
        } else {
            atk5_nonunit_pairs++;
        }
    }

    /* =====================================================================
     * Part 2: Active Defense Verification on Candidate Repair RB-PLATRS
     * ===================================================================== */
    fprintf(stderr, "[2/3] Verifying candidate RB-PLATRS defenses across 4 x %d active trials...\n", TRIALS);
    rb_pp_t rpp;
    rb_setup(&rpp, &pf, &rng);
    platrs_pk_t *rb_ring16 = (platrs_pk_t *)calloc((size_t)N_ATK, sizeof(platrs_pk_t));
    platrs_sk_t *rb_sks16  = (platrs_sk_t *)calloc((size_t)N_ATK, sizeof(platrs_sk_t));
    for (int i = 0; i < N_ATK; i++) rb_keygen(&rb_ring16[i], &rb_sks16[i], &rpp, &rng);
    rb_ring_ctx_t rb_rc16;
    rb_ring_prepare(&rb_rc16, &rpp, rb_ring16, N_ATK);

    int rb_honest_ok = 0, rb_def_outsider_blocked = 0, rb_def_nonbinary_blocked = 0;
    int rb_def_framing_blocked = 0, rb_def_inflation_caught = 0;
    double rb_infl_dec_res_sum = 0.0;
    for (int t = 0; t < TRIALS; t++) {
        int signer = t % N_ATK;
        rb_sig_t rbs, rbs2;
        if (rb_sign(&rbs, &rpp, &rb_rc16, &rb_sks16[signer], &rb_ring16[signer], signer,
                    "rb-msg", "rb-ev", &rng, NULL) == 0 &&
            rb_sign(&rbs2, &rpp, &rb_rc16, &rb_sks16[signer], &rb_ring16[signer], signer,
                    "rb-msg-2", "rb-ev", &rng, NULL) == 0) {
            int jidx = -1;
            if (rb_verify(&rbs, &rpp, &rb_rc16, "rb-msg", "rb-ev") == 0 &&
                rb_link(&rpp, &rbs, &rbs2) == 1 &&
                rb_judge(&rpp, &rb_rc16, rb_ring16, &rbs, "rb-msg", "rb-ev", &jidx) == 0 &&
                jidx == signer) {
                rb_honest_ok++;
            }
        }

        /* Defense 1: Active outsider with fresh keypair NOT in rb_ring16 */
        platrs_pk_t pk_eve; platrs_sk_t sk_eve;
        rb_keygen(&pk_eve, &sk_eve, &rpp, &rng);
        rb_sig_t eve_sig;
        if (rb_sign(&eve_sig, &rpp, &rb_rc16, &sk_eve, &pk_eve, 0,
                    "eve-msg", "rb-ev", &rng, NULL) == 0) {
            if (rb_verify(&eve_sig, &rpp, &rb_rc16, "eve-msg", "rb-ev") != 0)
                rb_def_outsider_blocked++;
        }

        /* Defense 2: Active prover committing before H_3 to non-binary selector b0[1] in {2..6} */
        rb_sig_t nb_sig;
        if (rb_active_nonbinary_attempt(&nb_sig, &rpp, &rb_rc16, &rb_sks16[signer],
                                        &rb_ring16[signer], signer, 2 + (t % 5),
                                        "nb-msg", "rb-ev", &rng)) {
            if (rb_verify(&nb_sig, &rpp, &rb_rc16, "nb-msg", "rb-ev") != 0)
                rb_def_nonbinary_blocked++;
        }

        /* Defense 3: Active ATK-3-style prover committing honestly to u_hat while encrypting victim's P2 in c2 */
        int vic = (signer + 3) % N_ATK;
        rb_sig_t frame_sig;
        if (rb_active_c2_frame_attempt(&frame_sig, &rpp, &rb_rc16, &rb_sks16[signer],
                                       &rb_ring16[signer], &rb_ring16[vic], signer,
                                       "frame-msg", "rb-ev", &rng)) {
            if (rb_verify(&frame_sig, &rpp, &rb_rc16, "frame-msg", "rb-ev") != 0)
                rb_def_framing_blocked++;
        }

        /* Defense 4: Active noise-inflating double-signer producing full RB-PLATRS signature (rb_verify == 0, rb_link == 0) */
        rb_sig_t infl_sig;
        if (rb_active_noise_inflate_sign(&infl_sig, &rpp, &rb_rc16, &rb_sks16[signer],
                                         &rb_ring16[signer], signer, "infl-msg", "rb-ev", &rng)) {
            int jidx = -1;
            vec_k_t rec_s;
            rb_open(&rpp, &infl_sig, &rec_s);
            int64_t mxr = 0;
            for (int j = 0; j < pf.k; j++)
                for (int c = 0; c < pf.d; c++) {
                    int64_t df = llabs(poly_centered(rec_s.v[j].c[c] - rb_ring16[signer].P2.v[j].c[c], pf.q));
                    if (df > mxr) mxr = df;
                }
            rb_infl_dec_res_sum += (double)mxr;
            if (rb_verify(&infl_sig, &rpp, &rb_rc16, "infl-msg", "rb-ev") == 0 &&
                rb_link(&rpp, &rbs, &infl_sig) == 0 &&
                rb_judge(&rpp, &rb_rc16, rb_ring16, &infl_sig, "infl-msg", "rb-ev", &jidx) == 0 &&
                jidx == signer) {
                rb_def_inflation_caught++;
            }
        }
    }

    /* =====================================================================
     * Part 3: Single-Core Latency & Signature Size Sweep N in {4..1024}
     * ===================================================================== */
    const int grid[] = {4, 8, 16, 32, 64, 128, 256, 512, 1024};
    const int ngrid = (int)(sizeof grid / sizeof grid[0]);
    const int REPS = 20, WARM = 3;

    fprintf(stderr, "[3/3] Benchmarking single-core latency across N in {4..1024} (%d reps + %d warmups)...\n", REPS, WARM);

    FILE *fp = fopen(json_path, "wb");
    if (!fp) { fprintf(stderr, "Cannot open %s\n", json_path); return 1; }

    fprintf(fp, "{\n");
    fprintf(fp, "  \"machine\": \"AMD Ryzen Threadripper 7960X (24C/48T, 384 GB DDR5, Windows 11 Pro, clang 22.1.4 -O3 -std=c11, single-threaded)\",\n");
    fprintf(fp, "  \"parameter_set\": {\"name\": \"Set-III\", \"d\": %d, \"q\": %lld, \"k\": %d, \"l\": %d, \"eta\": %d, \"omega\": %d},\n",
            pf.d, (long long)pf.q, pf.k, pf.l, pf.eta, pf.omega);
    fprintf(fp, "  \"cryptanalysis_platrs\": {\n");
    fprintf(fp, "    \"trials\": %d,\n", TRIALS);
    fprintf(fp, "    \"atk1_platrs2_verify_returns_enobind_stub\": %d,\n", atk1_enobind_stub);
    fprintf(fp, "    \"atk1_local_alg2_model_outsider_accept\": %d,\n", atk1_alg2_model_outsider_accept);
    fprintf(fp, "    \"atk1_local_alg2_model_judge_acquit\": %d,\n", atk1_alg2_model_judge_acquit);
    fprintf(fp, "    \"atk2_full_fs_nonbinary_selector_accept\": %d,\n", atk2_full_fs_nonbinary_accept);
    fprintf(fp, "    \"atk2_max_lo_observed\": %lld,\n", (long long)atk2_max_lo_obs);
    fprintf(fp, "    \"atk2_verifier_lo_bound\": %lld,\n", (long long)1 << (p2ctx.sel.KA - 1));
    fprintf(fp, "    \"atk3_c11_link_hon_verify_ok\": %d,\n", atk3_verify_ok);
    fprintf(fp, "    \"atk3_c11_link_hon_link_ok\": %d,\n", atk3_link_ok);
    fprintf(fp, "    \"atk3_c11_link_hon_open_mismatch\": %d,\n", atk3_framed_victim);
    fprintf(fp, "    \"atk3_c11_platrs2_judge_acquit\": %d,\n", atk3_judge_acquit);
    fprintf(fp, "    \"atk4a_c11_tier2_judge_acquit\": %d,\n", atk4_c11_evade);
    fprintf(fp, "    \"atk4b_local_alg2_b500_judge_acquit\": %d,\n", atk4_paper500_evade);
    fprintf(fp, "    \"atk4b_local_alg2_b500_mean_dec_residual\": %.1f,\n", atk4_paper500_res_sum / (double)TRIALS);
    fprintf(fp, "    \"atk4b_local_alg2_b500_min_dec_residual\": %lld,\n", (long long)atk4_paper500_min_res);
    fprintf(fp, "    \"atk5_weight20_pair_and_1_plus_X_unit\": %d,\n", (inv_ok && exact_1px_is_one) ? 1 : 0);
    fprintf(fp, "    \"atk5_exact_1_plus_X_inv_norm_inf\": %lld,\n", (long long)exact_1px_norm);
    fprintf(fp, "    \"atk5_prop22_claimed_2B_bound\": 1000,\n");
    fprintf(fp, "    \"atk5_random_unit_challenge_pairs\": %d,\n", atk5_unit_pairs);
    fprintf(fp, "    \"atk5_random_nonunit_challenge_pairs\": %d,\n", atk5_nonunit_pairs);
    fprintf(fp, "    \"atk5_prop22_norm_violations\": %d,\n", atk5_prop22_violated);
    fprintf(fp, "    \"atk5_mean_quotient_norm_inf\": %.1f\n",
            atk5_unit_pairs > 0 ? atk5_quot_norm_sum / (double)atk5_unit_pairs : 0.0);
    fprintf(fp, "  },\n");

    fprintf(fp, "  \"defense_rb_platrs\": {\n");
    fprintf(fp, "    \"trials\": %d,\n", TRIALS);
    fprintf(fp, "    \"honest_completeness_link_judge_ok\": %d,\n", rb_honest_ok);
    fprintf(fp, "    \"active_outsider_forgery_blocked\": %d,\n", rb_def_outsider_blocked);
    fprintf(fp, "    \"active_nonbinary_selector_blocked\": %d,\n", rb_def_nonbinary_blocked);
    fprintf(fp, "    \"active_c2_substitution_blocked\": %d,\n", rb_def_framing_blocked);
    fprintf(fp, "    \"active_noise_inflated_sig_attributed\": %d,\n", rb_def_inflation_caught);
    fprintf(fp, "    \"active_noise_inflated_mean_dec_residual\": %.1f\n", rb_infl_dec_res_sum / (double)TRIALS);
    fprintf(fp, "  },\n");

    fprintf(fp, "  \"scaling_sweep\": [\n");
    for (int gi = 0; gi < ngrid; gi++) {
        int N = grid[gi];
        platrs_pk_t *ringN = (platrs_pk_t *)calloc((size_t)N, sizeof(platrs_pk_t));
        platrs_sk_t *sksN  = (platrs_sk_t *)calloc((size_t)N, sizeof(platrs_sk_t));
        for (int i = 0; i < N; i++) platrs_keygen(&ringN[i], &sksN[i], &pp, &rng);

        platrs_pk_t *rbringN = (platrs_pk_t *)calloc((size_t)N, sizeof(platrs_pk_t));
        platrs_sk_t *rbsksN  = (platrs_sk_t *)calloc((size_t)N, sizeof(platrs_sk_t));
        for (int i = 0; i < N; i++) rb_keygen(&rbringN[i], &rbsksN[i], &rpp, &rng);
        rb_ring_ctx_t rcN;
        rb_ring_prepare(&rcN, &rpp, rbringN, N);

        platrs2_resize(&p2ctx, N);
        platrs2_sig_t p2s;
        platrs2_sig_alloc(&p2s, &p2ctx);
        rb_sig_t rbs;

        double p2_sign_t[REPS], p2_verat_t[REPS], p2_judge_t[REPS];
        double rb_sign_t[REPS], rb_ver_t[REPS], rb_open_t[REPS], rb_judge_t[REPS];
        int rb_att_sum = 0;

        for (int r = -WARM; r < REPS; r++) {
            int idx = (r + WARM) % N;
            double t0 = wall_ms();
            platrs2_sign(&p2ctx, &p2s, &pp, &sksN[idx], &ringN[idx], "bench-msg", "bench-ev", ringN, N, &rng, NULL);
            double t1 = wall_ms();
            platrs2_verify_at(&p2ctx, &p2s, &pp, "bench-msg", "bench-ev", ringN, N, idx);
            double t2 = wall_ms();
            int jout = -1;
            platrs2_judge(&p2ctx, &pp, &p2s, "bench-msg", "bench-ev", ringN, N, &jout);
            double t3 = wall_ms();

            int att = 0;
            double u0 = wall_ms();
            int s_rc = rb_sign(&rbs, &rpp, &rcN, &rbsksN[idx], &rbringN[idx], idx, "bench-msg", "bench-ev", &rng, &att);
            double u1 = wall_ms();
            int v_rc = rb_verify(&rbs, &rpp, &rcN, "bench-msg", "bench-ev");
            double u2 = wall_ms();
            vec_k_t p2_rec;
            rb_open(&rpp, &rbs, &p2_rec);
            double u3 = wall_ms();
            int rbj_idx = -1;
            int j_rc = rb_judge(&rpp, &rcN, rbringN, &rbs, "bench-msg", "bench-ev", &rbj_idx);
            double u4 = wall_ms();

            if (s_rc != 0 || v_rc != 0 || j_rc != 0 || rbj_idx != idx) {
                fprintf(stderr, "FATAL benchmark check failed at N=%d: s=%d v=%d j=%d idx=%d/%d\n",
                        N, s_rc, v_rc, j_rc, rbj_idx, idx);
                return 2;
            }
            if (r >= 0) {
                p2_sign_t[r]  = t1 - t0;
                p2_verat_t[r] = t2 - t1;
                p2_judge_t[r] = t3 - t2;
                rb_sign_t[r]  = u1 - u0;
                rb_ver_t[r]   = u2 - u1;
                rb_open_t[r]  = u3 - u2;
                rb_judge_t[r] = u4 - u3;
                rb_att_sum   += att;
            }
        }

        double p2s_m, p2s_sd, p2s_md, p2v_m, p2v_sd, p2v_md, p2j_m, p2j_sd, p2j_md;
        double rbs_m, rbs_sd, rbs_md, rbv_m, rbv_sd, rbv_md, rbo_m, rbo_sd, rbo_md, rbj_m, rbj_sd, rbj_md;
        compute_stats(p2_sign_t,  REPS, &p2s_m, &p2s_sd, &p2s_md);
        compute_stats(p2_verat_t, REPS, &p2v_m, &p2v_sd, &p2v_md);
        compute_stats(p2_judge_t, REPS, &p2j_m, &p2j_sd, &p2j_md);
        compute_stats(rb_sign_t,  REPS, &rbs_m, &rbs_sd, &rbs_md);
        compute_stats(rb_ver_t,   REPS, &rbv_m, &rbv_sd, &rbv_md);
        compute_stats(rb_open_t,  REPS, &rbo_m, &rbo_sd, &rbo_md);
        compute_stats(rb_judge_t, REPS, &rbj_m, &rbj_sd, &rbj_md);

        size_t p2_bytes = platrs2_sig_size(&p2ctx, &pf);
        size_t rb_bytes = rb_sig_bytes(&rpp, &rcN);

        fprintf(stderr, "  N=%4d | PLATRS: size=%6zu B sign=%.3f ms ver_at=%.3f ms | RB-PLATRS: size=%6zu B sign=%.3f ms pub_ver=%.3f ms\n",
                N, p2_bytes, p2s_m, p2v_m, rb_bytes, rbs_m, rbv_m);

        fprintf(fp, "    {\"N\": %d, \"B0\": %d, \"B1\": %d, "
                    "\"platrs_bytes\": %zu, \"rb_platrs_bytes\": %zu, "
                    "\"platrs_sign_mean_ms\": %.4f, \"platrs_sign_sd_ms\": %.4f, \"platrs_sign_med_ms\": %.4f, "
                    "\"platrs_ver_at_mean_ms\": %.4f, \"platrs_ver_at_sd_ms\": %.4f, \"platrs_ver_at_med_ms\": %.4f, "
                    "\"platrs_judge_mean_ms\": %.4f, \"platrs_judge_sd_ms\": %.4f, "
                    "\"rb_sign_mean_ms\": %.4f, \"rb_sign_sd_ms\": %.4f, \"rb_sign_med_ms\": %.4f, "
                    "\"rb_pub_ver_mean_ms\": %.4f, \"rb_pub_ver_sd_ms\": %.4f, \"rb_pub_ver_med_ms\": %.4f, "
                    "\"rb_open_mean_ms\": %.4f, \"rb_judge_mean_ms\": %.4f, \"rb_judge_sd_ms\": %.4f, "
                    "\"rb_mean_attempts\": %.2f}%s\n",
                N, rcN.B0, rcN.B1, p2_bytes, rb_bytes,
                p2s_m, p2s_sd, p2s_md, p2v_m, p2v_sd, p2v_md, p2j_m, p2j_sd,
                rbs_m, rbs_sd, rbs_md, rbv_m, rbv_sd, rbv_md, rbo_m, rbj_m, rbj_sd,
                (double)rb_att_sum / (double)REPS, (gi + 1 < ngrid) ? "," : "");

        platrs2_sig_free(&p2s);
        rb_ring_free(&rcN);
        free(ringN); free(sksN);
        free(rbringN); free(rbsksN);
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);

    rb_ring_free(&rb_rc16);
    rb_pp_free(&rpp);
    platrs2_ctx_free(&p2ctx);
    free(ring_atk); free(sks_atk);
    free(rb_ring16); free(rb_sks16);

    fprintf(stderr, "DONE -> %s\n", json_path);
    return 0;
}
