# -*- coding: utf-8 -*-
import json, pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

BASE = pathlib.Path(__file__).resolve().parent.parent
DATA = json.loads((BASE / "experiments" / "benchmark_results.json").read_text(encoding="utf-8"))
FIGS = BASE / "figures"
FIGS.mkdir(parents=True, exist_ok=True)

rows = DATA["scaling_sweep"]
Ns = [r["N"] for r in rows]
p2_sign = [r["platrs_sign_mean_ms"] for r in rows]
p2_sign_sd = [r["platrs_sign_sd_ms"] for r in rows]
p2_ver_at = [r["platrs_ver_at_mean_ms"] for r in rows]
p2_ver_sd = [r["platrs_ver_at_sd_ms"] for r in rows]

rb_sign = [r["rb_sign_mean_ms"] for r in rows]
rb_sign_sd = [r["rb_sign_sd_ms"] for r in rows]
rb_ver = [r["rb_pub_ver_mean_ms"] for r in rows]
rb_ver_sd = [r["rb_pub_ver_sd_ms"] for r in rows]

p2_kib = [r["platrs_bytes"] / 1024.0 for r in rows]
rb_kib = [r["rb_platrs_bytes"] / 1024.0 for r in rows]

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Times New Roman", "DejaVu Serif"],
    "font.size": 8.5,
    "axes.labelsize": 8.5,
    "axes.titlesize": 9.0,
    "legend.fontsize": 7.4,
    "xtick.labelsize": 8.0,
    "ytick.labelsize": 8.0,
    "axes.linewidth": 0.75,
})

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.16, 2.65))

# Panel (a): Latency scaling
ax1.errorbar(Ns, p2_sign, yerr=p2_sign_sd, marker="s", markersize=4.2, linewidth=1.35,
             linestyle="--", color="#B82514", capsize=2.2, label="PLATRS Sign (official C11)")
ax1.errorbar(Ns, p2_ver_at, yerr=p2_ver_sd, marker="^", markersize=4.2, linewidth=1.25,
             linestyle=":", color="#D97706", capsize=2.2, label="PLATRS Verify-At (known index)")
ax1.errorbar(Ns, rb_sign, yerr=rb_sign_sd, marker="o", markersize=4.4, linewidth=1.45,
             linestyle="-", color="#0055B3", capsize=2.2, label="RB-PLATRS Sign (candidate)")
ax1.errorbar(Ns, rb_ver, yerr=rb_ver_sd, marker="D", markersize=4.0, linewidth=1.45,
             linestyle="-", color="#006B38", capsize=2.2, label="RB-PLATRS Public Verify (index-free)")

ax1.set_xscale("log", base=2)
ax1.set_xticks(Ns)
ax1.set_xticklabels([str(n) for n in Ns])
ax1.set_xlabel("Ring Size $N$")
ax1.set_ylabel("Single-Core Latency (ms)")
ax1.set_title("(a) Signing and Verification Latency vs. Ring Size")
ax1.grid(True, linestyle=":", linewidth=0.5, alpha=0.65)
ax1.legend(loc="best", frameon=True, framealpha=0.92, edgecolor="#CCCCCC")

# Panel (b): Signature size in KiB
ax2.plot(Ns, p2_kib, marker="s", markersize=4.2, linewidth=1.35, linestyle="--",
         color="#B82514", label="PLATRS (official C11 layout)")
ax2.plot(Ns, rb_kib, marker="o", markersize=4.4, linewidth=1.45, linestyle="-",
         color="#0055B3", label="RB-PLATRS (candidate bit-packed)")

ax2.set_xscale("log", base=2)
ax2.set_xticks(Ns)
ax2.set_xticklabels([str(n) for n in Ns])
ax2.set_xlabel("Ring Size $N$")
ax2.set_ylabel("Serialized Signature Size (KiB)")
ax2.set_title("(b) Bit-Packed Signature Size vs. Ring Size")
ax2.grid(True, linestyle=":", linewidth=0.5, alpha=0.65)
ax2.legend(loc="lower right", frameon=True, framealpha=0.92, edgecolor="#CCCCCC")

fig.tight_layout(pad=0.6, w_pad=1.2)
fig.savefig(FIGS / "fig_latency_scaling.pdf", bbox_inches="tight")
fig.savefig(FIGS / "fig_latency_scaling.png", dpi=300, bbox_inches="tight")
print("SAVED_FIGURES_OK")
