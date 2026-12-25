#!/usr/bin/env python3
"""Generate Figure 3 (wall_and_reserves.png) for Paper 4 Draft 2 at 300 DPI."""

# Standard Library
import argparse
import os

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np


def make_figure(out_png, out_rec):
    """Render two-panel Figure 3 at 300 DPI and write receipt."""
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.8, 4.7), dpi=300,
        gridspec_kw={'width_ratios': [1.10, 1.0]},
    )
    fig.patch.set_facecolor('white')

    # --- Panel (a): The theta = 1 wall in E(X, Y) <= K X Y^{-theta} ---
    labels = [
        'Decimal 1-window\n(Thm 1 / Prop 3)',
        'Decimal 2-window\n(Paper 2 / Thm 5)',
        'Classical 1-window\n(Thm 1 / Lagarias)',
        'Classical 2-window\n(Paper 1 / Thm 5)',
        'Sparse-edit countermodel\n' + r'$E(X,Y) \leq 6 X/Y$ (Thm 8 / Lem 10)',
    ]
    thetas = [0.0051726, 0.0052334, 0.050044, 0.055240, 1.000000]
    val_lbls = [
        '0.0051726', '0.0052334', '0.050044', '0.055240', '1.0000',
    ]
    cols = ['#5DADE2', '#1B4F72', '#7F8C8D', '#1E6B45', '#B9770E']
    y_pos = np.arange(len(labels))
    bars = ax1.barh(
        y_pos, thetas, height=0.56, color=cols,
        edgecolor='#163A54', linewidth=0.6, zorder=3,
    )
    ax1.invert_yaxis()
    ax1.set_xscale('log')
    ax1.set_xlim(2e-3, 3.2)
    ax1.axvline(
        1.0, color='#A62626', linestyle='--', linewidth=1.8, zorder=4,
    )
    ax1.axvspan(1.0, 3.2, color='#FCEAEA', alpha=0.65, zorder=1)
    for bar, val, txt in zip(bars, thetas, val_lbls):
        y_mid = bar.get_y() + bar.get_height() / 2
        if val >= 0.5:
            ax1.text(
                val * 0.86, y_mid, txt,
                va='center', ha='right', fontsize=7.2, fontweight='bold',
                color='white', zorder=5,
            )
        else:
            ax1.text(
                val * 1.12, y_mid, txt,
                va='center', ha='left', fontsize=7.2, fontweight='bold',
                color='#1A1A1A', zorder=5,
            )
    ax1.text(
        1.75, 1.05,
        r'$\theta > 1$:' '\nfinite global\nattractor\n(cycles\nunidentified)',
        fontsize=6.9, fontweight='bold', color='#A62626',
        ha='center', va='center',
        bbox=dict(
            boxstyle='square,pad=0.3', facecolor='white',
            edgecolor='#A62626', linewidth=0.8, alpha=0.92,
        ),
        zorder=5,
    )
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(labels, fontsize=7.3)
    ax1.set_xlabel(
        r'Passage saving exponent $\theta$ in $E(X, Y) \leq K X Y^{-\theta}$'
        ' (log scale)',
        fontsize=8.3,
    )
    ax1.set_title(
        r'(a) The $\theta = 1$ Wall Across Proved Savings & Countermodel',
        fontsize=9.2, fontweight='bold', color='#163A54', pad=8,
    )
    ax1.grid(True, axis='x', linestyle=':', alpha=0.5, zorder=0)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # --- Panel (b): Classical inverse-tree height-reserve vs ceilings ---
    ks = np.array([9, 10, 12, 14])
    s_cert = np.array([34 / 41, 5 / 6, 6 / 7, 7 / 8])
    s_unres = 1.0 - 1.0 / (48.0 * ks * (3.0 ** ks))
    ceil_24 = 135.0 / 139.0

    ax2.plot(
        ks, s_cert, 'o-', color='#1B4F72', linewidth=2.1, markersize=6.5,
        label=r'Certified cap-24 reserve $s$ ($Q = 3^k$)', zorder=4,
    )
    for kv, sv, lbl in zip(
        ks, s_cert, ['34/41', '5/6', '6/7', '7/8\n(79.7M states)'],
    ):
        dy = -0.015 if kv == 9 else 0.012
        va = 'top' if dy < 0 else 'bottom'
        ax2.annotate(
            lbl, (kv, sv), xytext=(kv, sv + dy),
            fontsize=7.0, fontweight='bold', color='#1B4F72',
            ha='center', va=va, zorder=5,
        )
    ax2.axhline(
        0.84, color='#4A5568', linestyle='-.', linewidth=1.4,
        label='Krasikov–Lagarias (2003) baseline 0.84', zorder=2,
    )
    ax2.axhline(
        ceil_24, color='#B9770E', linestyle='--', linewidth=1.7,
        label=r'Cap-24 ceiling $135/139 = 0.9712$ (all $k$)', zorder=3,
    )
    ax2.axhline(
        1.0, color='#A62626', linestyle=':', linewidth=1.5,
        label=r'Unrestricted fixed-$k$ gap $1 - 1/(48 k 3^k) < 1$', zorder=2,
    )
    ax2.fill_between(
        [8.5, 14.6], ceil_24, 1.01, color='#FDF6E7', alpha=0.80, zorder=1,
    )
    ax2.text(
        11.5, 0.985,
        r'Excluded at cap $H = 24$ for every $Q = 3^k$',
        fontsize=6.8, color='#8A5A00', ha='center', va='center',
        fontweight='bold', zorder=4,
    )
    ax2.set_xlim(8.5, 14.6)
    ax2.set_ylim(0.79, 1.015)
    ax2.set_xticks([9, 10, 11, 12, 13, 14])
    ax2.set_xlabel(r'Modulus exponent $k$ in $Q = 3^k$', fontsize=8.5)
    ax2.set_ylabel(r'First-landing exponent $s$', fontsize=8.5)
    ax2.set_title(
        '(b) Classical Inverse-Tree Reserve Certificates vs. Ceilings',
        fontsize=9.2, fontweight='bold', color='#163A54', pad=8,
    )
    ax2.grid(True, linestyle=':', alpha=0.5, zorder=0)
    ax2.legend(loc='lower right', fontsize=6.7, framealpha=0.95)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    fig.tight_layout(w_pad=1.6)
    fig.savefig(out_png, dpi=300, bbox_inches='tight', facecolor='white')
    plt.close(fig)

    with open(out_rec, 'w', encoding='utf-8') as fh:
        fh.write(
            'Figure 3 receipt: wall_and_reserves.png\n'
            f'  dpi=300, theta_wall=1.0, cap24_ceil={ceil_24:.6f}, '
            f's_unres_k14={s_unres[-1]:.12f}, status=PASS\n'
        )


def main():
    """CLI entrypoint with single-letter flags."""
    here = os.path.dirname(os.path.abspath(__file__))
    parser = argparse.ArgumentParser(description='Render Paper 4 Draft 2 Figure 3.')
    parser.add_argument(
        '-o', '--output',
        default=os.path.join(here, 'wall_and_reserves.png'),
        help='Output PNG path.',
    )
    parser.add_argument(
        '-r', '--receipt',
        default=os.path.join(here, 'wall_and_reserves.out'),
        help='Output receipt path.',
    )
    args = parser.parse_args()
    make_figure(args.output, args.receipt)


if __name__ == '__main__':
    main()
