#!/usr/bin/env python3
"""Generate publication-grade 300-DPI figures for brocard-ramanujan-factorial."""

from __future__ import annotations

# Standard Library
import math
from pathlib import Path
import sys

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
PAPER_DIR = HERE.parent
sys.path.insert(0, str(PAPER_DIR))

# First Party
import compute  # noqa: E402

NAVY = '#1B365D'
TEAL = '#1E7A7A'
CRIMSON = '#B22234'
SLATE = '#4A5568'
GOLD = '#C68B17'
LIGHT_BG = '#F7F9FC'


def configure_style() -> None:
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 9.5,
        'axes.titlesize': 10.5,
        'axes.titleweight': 'bold',
        'axes.labelsize': 9.5,
        'axes.edgecolor': '#CBD5E1',
        'axes.linewidth': 0.9,
        'xtick.labelsize': 8.5,
        'ytick.labelsize': 8.5,
        'legend.fontsize': 8.3,
        'legend.frameon': True,
        'legend.facecolor': 'white',
        'legend.edgecolor': '#CBD5E1',
        'grid.color': '#E2E8F0',
        'grid.linewidth': 0.7,
    })


def make_hero_figure() -> None:
    """Hero figure: (A) Mod-8 2-adic Laurent trichotomy; (B) 19-prime QR sieve decay."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 3.95), dpi=300)
    fig.patch.set_facecolor('white')

    # --- Panel A: log_2 D(2r) for r = 1..20 ---
    rs = list(range(1, 21))
    exp_0, rs_0 = [], []
    exp_2, rs_2 = [], []
    exp_odd, rs_odd = [], []
    for r in rs:
        d_val = compute.theoretical_laurent_denom(r)
        lg = d_val.bit_length() - 1
        if r % 4 == 0:
            rs_0.append(r)
            exp_0.append(lg)
        elif r % 4 == 2:
            rs_2.append(r)
            exp_2.append(lg)
        else:
            rs_odd.append(r)
            exp_odd.append(lg)

    ax1.set_facecolor(LIGHT_BG)
    ax1.grid(True, linestyle='--', alpha=0.8, zorder=0)
    ax1.plot(rs_odd, exp_odd, color=CRIMSON, marker='^', markersize=6.5, linewidth=1.7,
             label=r'$r$ odd ($k=4m+2$): $2r - s_2(r)$', zorder=3)
    ax1.plot(rs_2, exp_2, color=TEAL, marker='s', markersize=6.0, linewidth=1.7,
             label=r'$r \equiv 2\ (\mathrm{mod}\ 4)$ ($k=8s+4$): $v_2((r/2)!)$', zorder=3)
    ax1.plot(rs_0, exp_0, color=NAVY, marker='o', markersize=6.8, linewidth=2.0,
             label=r'$r \equiv 0\ (\mathrm{mod}\ 4)$ ($k=8s$): $D(8s)=1$', zorder=4)

    ax1.annotate(r'Pure integer $A_{4s}\in\mathbb{Z}[x]$' + '\n' + r'($\log_2 D = 0$ for all $k=8s$)',
                 xy=(12, 0), xytext=(8.6, 8.2),
                 fontsize=8.2, color=NAVY, fontweight='bold',
                 bbox=dict(boxstyle='round,pad=0.3', fc='white', ec=NAVY, alpha=0.92),
                 arrowprops=dict(arrowstyle='->', color=NAVY, lw=1.1))

    ax1.set_title('(A) Mod-8 2-Adic Laurent Denominator Trichotomy', color=NAVY, pad=8)
    ax1.set_xlabel(r'Half-length $r = k/2$ ($k \in \{2, 4, \dots, 40\}$)')
    ax1.set_ylabel(r'Denominator exponent $\log_2 D(2r)$')
    ax1.set_xlim(0.4, 20.6)
    ax1.set_ylim(-2.2, 39.5)
    ax1.set_xticks([2, 4, 6, 8, 10, 12, 14, 16, 18, 20])
    ax1.legend(loc='upper left', framealpha=0.95)

    # --- Panel B: 19-prime QR sieve survival curve on n <= 161,000 ---
    sieve_max = 161000
    sieve_primes = []
    cand = sieve_max + 1
    while len(sieve_primes) < 22:
        if compute.is_prime(cand):
            sieve_primes.append(cand)
        cand += 1
    alive = bytearray([1]) * (sieve_max + 1)
    alive[0] = 0
    passes = [0]
    surv = [sieve_max - 3]
    for step, mod_p in enumerate(sieve_primes, start=1):
        qr_mask = bytearray(mod_p)
        for root in range((mod_p + 1) // 2):
            qr_mask[(root * root) % mod_p] = 1
        fact_mod = 1
        for n_val in range(1, sieve_max + 1):
            fact_mod = (fact_mod * n_val) % mod_p
            if alive[n_val]:
                res = fact_mod + 1
                if res == mod_p:
                    res = 0
                if not qr_mask[res]:
                    alive[n_val] = 0
        rem = sum(alive) - int(alive[4]) - int(alive[5]) - int(alive[7])
        passes.append(step)
        surv.append(rem)
        if rem == 0:
            break

    ax2.set_facecolor(LIGHT_BG)
    ax2.grid(True, which='major', linestyle='--', alpha=0.8, zorder=0)
    env = [(sieve_max - 3) / (2 ** i) for i in passes]
    surv_plot = [max(0.25, s) for s in surv]
    ax2.semilogy(passes, env, linestyle='--', color=SLATE, linewidth=1.4,
                 label=r'Reference curve $(N-3)\cdot 2^{-i}$', zorder=2)
    ax2.semilogy(passes[:-1], surv_plot[:-1], color=NAVY, marker='o', markersize=4.8,
                 linewidth=1.8, label='Non-Brown survivors ($n \\notin \\{4,5,7\\}$)', zorder=3)
    ax2.scatter([passes[-1]], [0.32], color=CRIMSON, marker='*', s=95, zorder=5,
                label=r'Pass 19 ($p_{19}=161{,}233$): $0$ remain')

    ax2.annotate('All non-Brown $n \\leq 161{,}000$\neliminated above $n_{\\min}=160{,}505$',
                 xy=(19, 0.34), xytext=(1.2, 1.5),
                 fontsize=8.1, color=CRIMSON, fontweight='bold',
                 bbox=dict(boxstyle='round,pad=0.3', fc='white', ec=CRIMSON, alpha=0.95),
                 arrowprops=dict(arrowstyle='->', color=CRIMSON, lw=1.1, connectionstyle='arc3,rad=0.12'))

    ax2.set_title('(B) 19-Prime QR Sieve Exclusion ($1 \\leq n \\leq 161{,}000$)', color=NAVY, pad=8)
    ax2.set_xlabel(r'Sieve pass $i$ ($p_1 = 161{,}009, \dots, p_{19} = 161{,}233$)')
    ax2.set_ylabel('Surviving candidates (log scale)')
    ax2.set_xlim(-0.5, 19.8)
    ax2.set_ylim(0.20, 3.5e5)
    ax2.set_xticks([0, 3, 6, 9, 12, 15, 18, 19])
    ax2.legend(loc='upper right', framealpha=0.95)

    plt.tight_layout(pad=1.4)
    out_path = HERE / 'hero_laurent_sieve.png'
    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    print(f'Wrote {out_path}')


def make_runge_sieve_figure() -> None:
    """Analytical figure: (A) Horner-Taylor cutoffs X_0(k); (B) Sieve cost-model scaling."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 3.95), dpi=300)
    fig.patch.set_facecolor('white')

    # --- Panel A: Horner-Taylor Runge cutoffs X_0(k) ---
    ks = [2, 6, 8, 10, 12, 14, 16, 20, 24]
    x0_vals = [compute.minimal_runge_cutoff(k) for k in ks]
    # Use max(0.8, x0) on log scale with explicit exact label at every bar
    plot_y = [max(0.8, v) for v in x0_vals]
    colors = [CRIMSON if (k // 2) % 2 == 1 else (NAVY if (k // 2) % 4 == 0 else TEAL) for k in ks]

    ax1.set_facecolor(LIGHT_BG)
    ax1.grid(True, axis='y', linestyle='--', alpha=0.8, zorder=0)
    for k, y_v, raw_v, col in zip(ks, plot_y, x0_vals, colors):
        ax1.bar(
            k, y_v, width=1.25,
            color=col,
            edgecolor=col,
            linewidth=1.5,
            zorder=3,
        )
        lbl = f'{raw_v:,}'
        y_txt = y_v * 1.45 if raw_v > 0 else 1.25
        ax1.text(k, y_txt, lbl, ha='center', va='bottom', fontsize=6.6, color=col, fontweight='bold')

    ax1.set_yscale('log')
    ax1.set_ylim(0.5, 5e9)
    ax1.set_xlim(0.5, 26.2)
    ax1.set_xticks(ks)
    ax1.set_title('(A) Horner-Taylor Runge Cutoffs $X_0(k)$ by Class mod 8', color=NAVY, pad=8)
    ax1.set_xlabel('Even curve length $k$ (all nine boxes proved in pure-kernel Lean 4)')
    ax1.set_ylabel(r'Certified cutoff $X_0(k)$ (log scale)')

    from matplotlib.patches import Patch
    handles = [
        Patch(facecolor=NAVY, edgecolor=NAVY, label=r'$k=8s$ ($D=1$)'),
        Patch(facecolor=TEAL, edgecolor=TEAL, label=r'$k=8s+4$'),
        Patch(facecolor=CRIMSON, edgecolor=CRIMSON, label=r'$k=4m+2$'),
    ]
    ax1.legend(handles=handles, loc='upper left', ncol=2, framealpha=0.96)

    # --- Panel B: Sieve cost per unit N across log_10 N = 2..15 ---
    exps = np.arange(2, 16)
    c2r_norm = []
    cmul_norm = []
    cring_norm = []
    h_lb = []
    for exp_n in exps:
        n_val = 10 ** int(exp_n)
        k_pass = compute.nat_log2(n_val) + 1
        h_half = compute.nat_log2(n_val) // 2
        sq_n = math.isqrt(n_val)
        c2r = sum(min(n_val, (n_val // (1 << i)) * sq_n) for i in range(k_pass))
        cmul = sum(
            (n_val // (1 << (i // 2)) + 1) + (1 << (i // 2)) ** 2 + (n_val // (1 << i)) * (1 << (i // 2))
            for i in range(k_pass)
        )
        m_log = compute.nat_log2(k_pass) + 1
        i0 = 3 * m_log
        cring = 0
        for i in range(k_pass):
            b_i = 1 if i < i0 else min(sq_n, 1 << ((2 * i) // 3))
            if b_i <= 1:
                cring += n_val
            else:
                cring += (n_val // b_i + b_i) * ((compute.nat_log2(b_i) + 1) ** 2) + (n_val // (1 << i)) * b_i
        c2r_norm.append(c2r / n_val)
        cmul_norm.append(cmul / n_val)
        cring_norm.append(cring / n_val)
        h_lb.append(h_half)

    ax2.set_facecolor(LIGHT_BG)
    ax2.grid(True, linestyle='--', alpha=0.8, zorder=0)
    ax2.plot(exps, c2r_norm, color=CRIMSON, marker='^', markersize=5.0, linewidth=1.8,
             label=r'Two-regime sum $C_{\mathrm{2R}}^{\mathrm{tot}}/N$ ($\Omega(\log N)$)')
    ax2.plot(exps, h_lb, color=CRIMSON, linestyle=':', linewidth=1.3,
             label=r'Two-regime lower bound $H = \lfloor\lfloor\log_2 N\rfloor/2\rfloor$')
    ax2.plot(exps, cring_norm, color=TEAL, marker='s', markersize=4.8, linewidth=1.8,
             label=r'Ring-op sum $C_{\mathrm{ring}}^{\mathrm{tot}}/N$ ($O(\log\log N)$)')
    ax2.plot(exps, cmul_norm, color=NAVY, marker='o', markersize=4.8, linewidth=1.8,
             label=r'Mul sum $C_{\mathrm{mul}}^{\mathrm{tot}}/N$ ($\leq 12$)')

    ax2.set_title('(B) Sieve Cost-Model Sums per Unit $N$', color=NAVY, pad=8)
    ax2.set_xlabel(r'$\log_{10} N$ ($S(i)=\lfloor N/2^i\rfloor$, $K=\lfloor\log_2 N\rfloor+1$)')
    ax2.set_ylabel('Total pass-sum cost / $N$')
    ax2.set_xlim(1.7, 15.3)
    ax2.set_ylim(0, 32)
    ax2.set_xticks([2, 4, 6, 8, 10, 12, 14, 15])
    ax2.legend(loc='upper left', framealpha=0.95)

    plt.tight_layout(pad=1.4)
    out_path = HERE / 'runge_and_sieve_cost.png'
    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    print(f'Wrote {out_path}')


if __name__ == '__main__':
    configure_style()
    make_hero_figure()
    make_runge_sieve_figure()
