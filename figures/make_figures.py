"""
Generate crisp publication-grade vector PDF figures for:
  "Every Spectral Switch Costs Memory: Sharp Robust Wigner-Smith Speed Limits
   for Passive Quantum Networks" (ARR-2026-6352FQW52B9AGB8Z, v2)
"""

from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def make_figures() -> None:
    root = Path(__file__).resolve().parents[1]
    fig_dir = root / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    ledger = json.loads((root / "data" / "stress_test_ledger.json").read_text(encoding="utf-8"))

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 9.5,
        "axes.titlesize": 10.0,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.linewidth": 0.8,
        "pdf.fonttype": 42,
    })

    # Figure 1: Certified degree fraction (symmetric & asymmetric) + Interferometric equality arc
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.4, 3.05), dpi=300)

    eps = np.linspace(0.0, 1.0 / np.sqrt(2.0), 400)
    frac_sym = np.maximum(0.0, 1.0 - (4.0 / np.pi) * np.arcsin(eps))
    ax1.plot(eps, frac_sym, color="#1b4f72", lw=2.0, label=r"symmetric ($\varepsilon_p = \varepsilon_s = \varepsilon$)")

    eps_asym = np.linspace(0.0, 0.99, 400)
    frac_zero_s = np.maximum(0.0, 1.0 - (2.0 / np.pi) * np.arcsin(eps_asym))
    ax1.plot(eps_asym, frac_zero_s, color="#b03a2e", lw=1.6, ls="--", label=r"one-sided ($\varepsilon_s = 0,\ \varepsilon_p = \varepsilon$)")
    ax1.axvline(1.0 / np.sqrt(2.0), color="#7f8c8d", lw=0.9, ls=":")
    ax1.annotate(r"$\varepsilon = 1/\sqrt{2}$" + "\n(cone contact)", xy=(1.0 / np.sqrt(2.0), 0.04),
                 xytext=(0.45, 0.22), fontsize=7.8, color="#555555",
                 arrowprops=dict(arrowstyle="->", color="#7f8c8d", lw=0.8))
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(-0.02, 1.05)
    ax1.set_xlabel(r"amplitude leakage $\varepsilon$")
    ax1.set_ylabel(r"certified fraction $2\alpha / \pi$ of $Mk$")
    ax1.set_title("Robust global degree law")
    ax1.grid(alpha=0.22, lw=0.5)
    ax1.legend(frameon=False, loc="upper right")

    # Right panel: equality arc of S_{k,M}
    phi = np.linspace(0.0, np.pi, 400)
    sig_pow = np.cos(phi / 2.0) ** 2
    loss_pow = np.sin(phi / 2.0) ** 2
    ep0, es0 = 0.25, 0.30
    phi_p = 2.0 * np.arcsin(ep0)
    phi_s = np.pi - 2.0 * np.arcsin(es0)
    ax2.plot(phi, sig_pow, color="#1b4f72", lw=2.0, label=r"signal power $\cos^2(\phi/2)$")
    ax2.plot(phi, loss_pow, color="#c0392b", lw=1.8, ls="--", label=r"loss power $\sin^2(\phi/2)$")
    ax2.axvspan(phi_p, phi_s, color="#d4e6f1", alpha=0.55, label=r"equality arc $[\phi_p, \phi_s]$")
    ax2.axvline(phi_p, color="#1b4f72", lw=0.9, ls=":")
    ax2.axvline(phi_s, color="#c0392b", lw=0.9, ls=":")
    ax2.text(phi_p + 0.04, 0.08, r"$\phi_p$", color="#1b4f72", fontsize=8.5)
    ax2.text(phi_s - 0.16, 0.08, r"$\phi_s$", color="#c0392b", fontsize=8.5)
    ax2.set_xlim(0.0, np.pi)
    ax2.set_ylim(-0.02, 1.05)
    ax2.set_xlabel(r"interferometric phase $\phi = M\theta$")
    ax2.set_ylabel("routed channel power")
    ax2.set_title(r"Finite-error equality arc ($\varepsilon_p = 0.25,\ \varepsilon_s = 0.30$)")
    ax2.grid(alpha=0.22, lw=0.5)
    ax2.legend(frameon=False, loc="center right")

    fig.tight_layout(w_pad=2.0)
    fig.savefig(fig_dir / "fig1_degree_and_equality.pdf", bbox_inches="tight")
    plt.close(fig)

    # Figure 2: Non-overlapping cone region + Empirical Potapov adversarial distribution
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.4, 3.05), dpi=300)

    # Left: (eps_p, eps_s) non-overlapping quarter-disk contours of 2*alpha/pi
    g = np.linspace(0.0, 1.0, 300)
    EP, ES = np.meshgrid(g, g)
    ALPHA_FRAC = np.maximum(0.0, 1.0 - (2.0 / np.pi) * (np.arcsin(EP) + np.arcsin(ES)))
    levels = [0.0, 0.2, 0.4, 0.6, 0.8, 1.0]
    cf = ax1.contourf(EP, ES, ALPHA_FRAC, levels=levels, cmap="Blues", alpha=0.85)
    cs_lines = ax1.contour(EP, ES, ALPHA_FRAC, levels=[0.2, 0.4, 0.6, 0.8], colors="#154360", linewidths=0.8)
    ax1.clabel(cs_lines, inline=True, fontsize=7.5, fmt="%.1f")
    # Plot exact quarter circle boundary ep^2 + es^2 = 1
    th = np.linspace(0.0, np.pi / 2.0, 200)
    ax1.plot(np.cos(th), np.sin(th), color="#922b21", lw=1.8, label=r"$\varepsilon_p^2 + \varepsilon_s^2 = 1$ ($\alpha=0$)")
    # Mark exact Pythagorean tomography example (7/25, 3/10)
    ax1.scatter([7.0 / 25.0], [3.0 / 10.0], color="#d35400", s=34, zorder=5, label=r"exact witness $(7/25,\, 3/10)$")
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(0.0, 1.0)
    ax1.set_aspect("equal", adjustable="box")
    ax1.set_xlabel(r"pass leakage $\varepsilon_p$")
    ax1.set_ylabel(r"stop leakage $\varepsilon_s$")
    ax1.set_title(r"Admissible cone $\varepsilon_p^2 + \varepsilon_s^2 < 1$")
    ax1.legend(frameon=False, loc="upper right", fontsize=7.6)

    # Right: Histogram of 512 random Blaschke-Potapov stress-test ratios
    tr_ratios = np.array(ledger["potapov_path_tests"]["trace_ratios_sample"])
    op_ratios = np.array(ledger["potapov_path_tests"]["lmax_ratios_sample"])
    bins = np.linspace(0.0, 1.02, 26)
    ax2.hist(tr_ratios, bins=bins, alpha=0.65, color="#1b4f72", edgecolor="white", lw=0.4,
             label=f"trace bound (max {tr_ratios.max():.4f})")
    ax2.hist(op_ratios, bins=bins, alpha=0.55, color="#d35400", edgecolor="white", lw=0.4,
             label=f"proper-delay bound (max {op_ratios.max():.4f})")
    ax2.axvline(1.0, color="#922b21", lw=1.5, ls="--", label="sharp theoretical ceiling = 1")
    ax2.set_xlim(0.0, 1.05)
    ax2.set_xlabel("observed ratio (lower bound / integrated Wigner–Smith action)")
    ax2.set_ylabel("count (512 random Potapov paths)")
    ax2.set_title("Adversarial Blaschke–Potapov path audit")
    ax2.grid(alpha=0.22, lw=0.5)
    ax2.legend(frameon=False, loc="upper left", fontsize=7.6)

    fig.tight_layout(w_pad=2.0)
    fig.savefig(fig_dir / "fig2_cone_and_audit.pdf", bbox_inches="tight")
    plt.close(fig)
    print("Generated vector figures in", fig_dir)


if __name__ == "__main__":
    make_figures()
