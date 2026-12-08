# -*- coding: utf-8 -*-
import json, pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = json.loads((ROOT / "experiments" / "benchmark_results.json").read_text(encoding="utf-8"))
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 8.5,
    "axes.titlesize": 9.2,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 7.7,
    "ytick.labelsize": 7.8,
    "legend.fontsize": 7.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

fig, axes = plt.subplots(1, 3, figsize=(11.6, 3.35), constrained_layout=True)

c_orig = "#c62828"
c_sf   = "#1565c0"
c_acc  = "#2e7d32"

# Panel (a): Live Velu Elliptic-Curve Falsification vs Repair Rates (%)
ax = axes[0]
t1 = DATA["tier1_live_velu_montgomery_F1021019"]
t2 = DATA["tier2_csifish258_n128"]
cats = [
    "Honest\nIBID",
    "Honest\nIBBS",
    "0-Key\nForgery",
    "Blindness\nBreak",
    "Branch δ\nLeak",
    "Valid\nExtractor",
]
orig_vals = [
    t1["orig_ibid_honest_accept"] / 10.0,
    t1["orig_ibbs_honest_accept"] / 10.0,
    t1["orig_zerokey_universal_forgery"] / 10.0,
    t1["orig_blindness_linkability"] / 10.0,
    t1["orig_witness_branch_leak"] / 10.0,
    t1["orig_special_soundness_fig2_valid"] / 10.0,
]
sf_vals = [
    t1["sf_ibid_honest_accept"] / 10.0,
    t1["sf_csiibbs_honest_accept"] / 10.0,
    t1["sf_csiibbs_forgery_accept"] / 10.0,
    2.0 * t2["blindness_adv"] * 100.0,
    2.0 * t2["witness_branch_adv"] * 100.0,
    t1["sf_special_soundness_valid"] / 10.0,
]
x = np.arange(len(cats))
w = 0.36
b1 = ax.bar(x - w/2, orig_vals, w, label="CSI-IBBS (arXiv:2509.06127v1)", color=c_orig, alpha=0.9, edgecolor="black", linewidth=0.5)
b2 = ax.bar(x + w/2, sf_vals,   w, label="SF-CSIIBBS (Ours)",            color=c_sf,   alpha=0.9, edgecolor="black", linewidth=0.5)
ax.set_ylabel("Empirical Rate (%) [1,000 Live Vélu Trials]")
ax.set_title("(a) Completeness, Breaks & Repair (E_A / F_1021019)")
ax.set_xticks(x)
ax.set_xticklabels(cats, fontsize=7.3)
ax.set_ylim(0, 136)
ax.grid(axis="y", linestyle="--", alpha=0.35)
for bar in b1:
    h = bar.get_height()
    ax.text(bar.get_x() + bar.get_width()/2, h + 1.8, f"{h:.0f}%", ha="center", va="bottom", fontsize=6.6, color=c_orig, fontweight="bold")
for bar in b2:
    h = bar.get_height()
    lbl = f"{h:.1f}%" if 0 < h < 5 else f"{h:.0f}%"
    ax.text(bar.get_x() + bar.get_width()/2, h + 1.8, lbl, ha="center", va="bottom", fontsize=6.6, color=c_sf, fontweight="bold")
ax.legend(loc="upper center", frameon=True, ncol=1, fontsize=7.0)

# Panel (b): Key & Self-Contained Signature Footprint at CSIDH-512 (KiB, log scale)
ax = axes[1]
sz = t2["sizes_bytes_csidh512"]
comp_labels = ["MPK", "USK", "UPK\n(Cert.)", "Core\nSig", "UPK +\nSig"]
o74  = np.array([sz["orig_table3_n74"]["mpk"], sz["orig_table3_n74"]["usk"], sz["orig_table3_n74"]["upk"], sz["orig_table3_n74"]["sig_core"], sz["orig_table3_n74"]["upk_plus_sig"]]) / 1024.0
o128 = np.array([sz["orig_n128_256bitN"]["mpk"], sz["orig_n128_256bitN"]["usk"], sz["orig_n128_256bitN"]["upk"], sz["orig_n128_256bitN"]["sig_core"], sz["orig_n128_256bitN"]["upk_plus_sig"]]) / 1024.0
sf128 = np.array([sz["sf_csiibbs_n128"]["mpk"], sz["sf_csiibbs_n128"]["usk"], sz["sf_csiibbs_n128"]["upk_certified"], sz["sf_csiibbs_n128"]["sig_core"], sz["sf_csiibbs_n128"]["self_contained_sig"]]) / 1024.0

x2 = np.arange(len(comp_labels))
w2 = 0.26
ax.bar(x2 - w2, o74,   w2, label="CSI-IBBS Table 3 (n=74)", color="#ef6c00", alpha=0.9, edgecolor="black", linewidth=0.5)
ax.bar(x2,      o128,  w2, label="CSI-IBBS (n=128)",        color=c_orig,    alpha=0.9, edgecolor="black", linewidth=0.5)
r3 = ax.bar(x2 + w2, sf128, w2, label="SF-CSIIBBS (n=128)", color=c_sf,      alpha=0.9, edgecolor="black", linewidth=0.5)
ax.set_yscale("log")
ax.set_ylim(0.015, 75.0)
ax.set_ylabel("Size at CSIDH-512 (KiB, log scale)")
ax.set_title("(b) Key & Wire Footprint Compression")
ax.set_xticks(x2)
ax.set_xticklabels(comp_labels)
ax.grid(axis="y", which="both", linestyle="--", alpha=0.3)
ratios = ["17.1×", "124×", "14.0×", "1.0×", "2.62×"]
for idx, bar in enumerate(r3):
    h = bar.get_height()
    ax.text(bar.get_x() + bar.get_width()*0.68, h * 1.22, ratios[idx], ha="center", va="bottom", fontsize=6.5, color=c_sf, fontweight="bold")
ax.legend(loc="lower right", frameon=True, fontsize=6.8)

# Panel (c): Scaling of Wire Footprint & 258-bit Torsor+RO Latency Across n in {64,128,192,256}
ax = axes[2]
sc = DATA["scaling"]
ns = [row["n"] for row in sc]
orig_kb = [row["orig_upk_plus_sig_bytes"] / 1024.0 for row in sc]
sf_kb   = [row["sf_self_contained_bytes"] / 1024.0 for row in sc]
ver_us  = [row["sf_verify_ms"] * 1000.0 for row in sc]

l1 = ax.plot(ns, orig_kb, "o--", color=c_orig, linewidth=1.6, markersize=5, label="CSI-IBBS (UPK+Sig KiB)")
l2 = ax.plot(ns, sf_kb,   "s-",  color=c_sf,   linewidth=1.8, markersize=5, label="SF-CSIIBBS Self-Contained (KiB)")
ax.set_xlabel("Challenge Dimension n (bits of OR soundness)")
ax.set_ylabel("Total Wire Size UPK + Sig (KiB)")
ax.set_title("(c) Scaling Across Dimension n = 64..256")
ax.set_xticks(ns)
ax.set_ylim(0, 55)
ax.grid(True, linestyle="--", alpha=0.35)

ax2 = ax.twinx()
l3 = ax2.plot(ns, ver_us, "^-.", color=c_acc, linewidth=1.5, markersize=5, label="SF Verify Torsor+RO (µs)")
ax2.set_ylabel("258-bit Z_N + SHAKE-256 (µs)", color=c_acc)
ax2.tick_params(axis="y", labelcolor=c_acc)
ax2.set_ylim(0, 95)

lines = l1 + l2 + l3
labels = [l.get_label() for l in lines]
ax.legend(lines, labels, loc="upper left", frameon=True, fontsize=6.8)

fig.savefig(FIG_DIR / "fig_csiibbs_evaluation.pdf", bbox_inches="tight")
fig.savefig(FIG_DIR / "fig_csiibbs_evaluation.png", dpi=240, bbox_inches="tight")
print("SAVED_FIG_OK")
