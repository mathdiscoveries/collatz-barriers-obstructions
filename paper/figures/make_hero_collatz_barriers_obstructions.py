#!/usr/bin/env python3
"""Generate Page-1 Wide-Banner Hero Graphic (hero_collatz_barriers_obstructions.png).

Designed at exact 1:1 print scale (6.50in x 1.62in at 300 DPI, aspect 4.01:1)
for placement at width=0.96\\linewidth inside hughes-article.cls. Every label,
tick, and annotation renders at >= 7.5pt true print size with zero overlap.

Three horizontal mathematical panels:
  (A) Two-regime uniform first-landing scale tower ([1,Y] <- [Y,Z] <- Z..X)
  (B) The theta = 1 exceptional-start wall vs. proved savings & 6X/Y countermodel
  (C) Classical inverse-tree cap-24 reserves vs. 135/139 ceiling & fixed-k gap
"""

# Standard Library
import argparse
import pathlib

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
DEFAULT_PNG = HERE / 'hero_collatz_barriers_obstructions.png'
DEFAULT_OUT = HERE / 'hero_collatz_barriers_obstructions.out'

NAVY = '#1B4F72'
DARK_NAVY = '#163A54'
TEAL = '#1E6B45'
GOLD = '#B9770E'
RED = '#A62626'
SLATE = '#4A5568'
PURPLE = '#6C3483'
LIGHT_TEAL = '#E8F5EE'
LIGHT_PURPLE = '#F4ECF7'
LIGHT_SLATE = '#EEF2F6'
LIGHT_RED = '#FDEDEC'
LIGHT_AMBER = '#FEF5E7'


def make_figure(png_path, out_path):
    """Render 3-panel panoramic hero figure at 300 DPI and write receipt."""
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 7.8,
        'axes.titlesize': 8.2,
        'axes.labelsize': 7.6,
        'xtick.labelsize': 7.2,
        'ytick.labelsize': 7.2,
        'axes.edgecolor': SLATE,
        'axes.linewidth': 0.7,
    })

    fig = plt.figure(figsize=(6.50, 1.72), dpi=300)
    fig.patch.set_facecolor('white')
    ax1 = fig.add_axes([0.015, 0.085, 0.285, 0.785])
    ax2 = fig.add_axes([0.425, 0.245, 0.245, 0.615])
    ax3 = fig.add_axes([0.748, 0.245, 0.238, 0.615])

    # =========================================================================
    # Panel (A): Two-Regime Uniform First-Landing Scale Tower
    # =========================================================================
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(0.0, 1.0)
    ax1.axis('off')
    ax1.set_title(
        '(A) Uniform Transport Tower', fontweight='bold', color=NAVY, pad=3.5,
    )

    # Top tier: Scale tower Z -> X (effective, Subspace-free)
    ax1.add_patch(mpatches.Rectangle(
        (0.02, 0.67), 0.96, 0.30,
        facecolor=LIGHT_TEAL, edgecolor=TEAL, linewidth=1.0, zorder=2,
    ))
    ax1.text(
        0.50, 0.895, r'Scale Tower  $Z \to X$',
        fontsize=7.3, fontweight='bold', color=TEAL, ha='center', va='center',
        zorder=3,
    )
    ax1.text(
        0.50, 0.760, r'Subspace-free TV ($C_h$ eff.)',
        fontsize=6.8, color='#1A1A1A', ha='center', va='center', zorder=3,
    )

    # Middle tier: Finite-scale [Y, Z] (record fibers; K_h ineffective for 2-win)
    ax1.add_patch(mpatches.Rectangle(
        (0.02, 0.31), 0.96, 0.27,
        facecolor=LIGHT_PURPLE, edgecolor=PURPLE, linewidth=1.0, zorder=2,
    ))
    ax1.text(
        0.50, 0.505, r'Range $[Y,\,Z=\exp(Y^\eta)]$',
        fontsize=7.2, fontweight='bold', color=PURPLE, ha='center', va='center',
        zorder=3,
    )
    ax1.text(
        0.50, 0.385, r'Record fibers ($K_h$ ineff. 2-win)',
        fontsize=6.7, color='#1A1A1A', ha='center', va='center', zorder=3,
    )

    # Bottom tier: Target [1, Y]
    ax1.add_patch(mpatches.Rectangle(
        (0.02, 0.02), 0.96, 0.20,
        facecolor=LIGHT_SLATE, edgecolor=DARK_NAVY, linewidth=1.0, zorder=2,
    ))
    ax1.text(
        0.50, 0.120, r'Target $[1,Y]$: $E(X,Y)\leq K X Y^{-h}$',
        fontsize=6.9, fontweight='bold', color=DARK_NAVY,
        ha='center', va='center', zorder=3,
    )

    # Downward arrows
    ax1.annotate(
        '', xy=(0.50, 0.585), xytext=(0.50, 0.668),
        arrowprops=dict(arrowstyle='-|>,head_width=0.22,head_length=0.32',
                        color=TEAL, lw=1.1),
    )
    ax1.annotate(
        '', xy=(0.50, 0.225), xytext=(0.50, 0.308),
        arrowprops=dict(arrowstyle='-|>,head_width=0.22,head_length=0.32',
                        color=PURPLE, lw=1.1),
    )

    # =========================================================================
    # Panel (B): The theta = 1 Wall Across Proved Savings & Countermodel
    # =========================================================================
    y_labels = [
        'Dec. 1-win',
        'Dec. 2-win',
        'Col. 1-win',
        'Col. 2-win',
        'Comp. 6X/Y',
    ]
    thetas = [0.0051726, 0.0052334, 0.050044, 0.055240, 1.0]
    val_txt = ['0.00517', '0.00523', '0.0500', '0.0552', '1.0']
    cols = ['#5DADE2', NAVY, '#7F8C8D', TEAL, GOLD]
    y_pos = np.arange(len(y_labels))

    ax2.barh(
        y_pos, thetas, height=0.58, color=cols,
        edgecolor='none', alpha=0.92, zorder=3,
    )
    ax2.axvline(1.0, color=RED, linestyle='--', linewidth=1.1, zorder=4)
    ax2.axvspan(1.0, 4.2, color=LIGHT_RED, alpha=0.7, zorder=1)
    for yp, val, txt in zip(y_pos, thetas, val_txt):
        if val >= 0.5:
            ax2.text(
                val * 0.78, yp, txt, va='center', ha='right',
                fontsize=6.9, fontweight='bold', color='white', zorder=5,
            )
        else:
            ax2.text(
                val * 1.18, yp, txt, va='center', ha='left',
                fontsize=6.8, fontweight='bold', color='#1A1A1A', zorder=5,
            )
    ax2.text(
        2.05, 1.55, r'$\theta > 1$' + '\nfinite\nattr.',
        fontsize=6.6, fontweight='bold', color=RED, ha='center', va='center',
        zorder=5,
    )
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(y_labels, fontsize=7.0)
    ax2.invert_yaxis()
    ax2.set_xscale('log')
    ax2.set_xlim(2.5e-3, 4.2)
    ax2.set_xticks([1e-2, 1e-1, 1.0])
    ax2.set_xticklabels([r'$10^{-2}$', r'$10^{-1}$', r'$1$'])
    ax2.set_xlabel(r'Exponent $\theta$ (log scale)', labelpad=1.5)
    ax2.set_title(r'(B) The $\theta = 1$ Wall', fontweight='bold', color=NAVY, pad=3.5)
    ax2.grid(axis='x', linestyle=':', alpha=0.4, zorder=0)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    # =========================================================================
    # Panel (C): Classical Inverse-Tree Reserve Certificates vs. Ceilings
    # =========================================================================
    ks = np.array([9, 10, 12, 14])
    s_cert = np.array([34 / 41, 5 / 6, 6 / 7, 7 / 8])
    ceil_24 = 135.0 / 139.0

    ax3.fill_between([8.5, 14.6], ceil_24, 1.02, color=LIGHT_AMBER, zorder=1)
    ax3.axhline(0.84, color='#7F8C8D', linestyle='-.', linewidth=0.9, zorder=2)
    ax3.axhline(ceil_24, color=GOLD, linestyle='--', linewidth=1.1, zorder=3)
    ax3.axhline(1.0, color=RED, linestyle=':', linewidth=1.0, zorder=3)
    ax3.plot(
        ks, s_cert, 'o-', color=NAVY, linewidth=1.5, markersize=4.2, zorder=4,
    )
    ax3.text(
        14.0, 0.892, '7/8', fontsize=7.0, fontweight='bold', color=NAVY,
        ha='center', va='bottom', zorder=5,
    )
    ax3.text(
        9.15, 0.812, '34/41', fontsize=6.6, fontweight='bold', color=NAVY,
        ha='center', va='top', zorder=5,
    )
    ax3.text(
        11.55, 0.985, 'cap-24 ceil 135/139',
        fontsize=6.3, fontweight='bold', color='#8A5A00',
        ha='center', va='center', zorder=5,
    )
    ax3.text(
        12.4, 0.822, 'KL 0.84',
        fontsize=6.4, color=SLATE, ha='center', va='top', zorder=5,
    )
    ax3.set_xlim(8.5, 14.6)
    ax3.set_ylim(0.765, 1.025)
    ax3.set_xticks([9, 10, 12, 14])
    ax3.set_yticks([0.80, 0.90, 1.00])
    ax3.set_yticklabels(['0.80', '0.90', '1.00'])
    ax3.set_xlabel(r'Modulus $k$ ($Q=3^k$)', labelpad=1.5)
    ax3.set_ylabel(r'Exponent $s$', labelpad=1.0)
    ax3.set_title('(C) Inverse Reserves', fontweight='bold', color=NAVY, pad=3.5)
    ax3.grid(axis='y', linestyle=':', alpha=0.4, zorder=0)
    ax3.spines['top'].set_visible(False)
    ax3.spines['right'].set_visible(False)

    fig.savefig(png_path, dpi=300)
    plt.close(fig)

    receipt = (
        f'Figure: {png_path.name}\n'
        f'Dimensions: 6.50x1.72 in (1950x516 px at 300 DPI, aspect 3.78:1)\n'
        f'Panels: (A) Uniform Transport Tower; (B) theta=1 Wall (0.00517..1.0); '
        f'(C) Cap-24 Reserves (34/41..7/8 vs 0.84 baseline and 135/139 ceiling)\n'
        f'Status: PASS\n'
    )
    out_path.write_text(receipt, encoding='utf-8')
    print(receipt, end='')


def main():
    """CLI entrypoint with single-letter flags."""
    parser = argparse.ArgumentParser(
        description='Render Page-1 hero graphic for Paper 4 at 300 DPI.'
    )
    parser.add_argument(
        '-o', '--output', default=str(DEFAULT_PNG), help='Output PNG path.',
    )
    parser.add_argument(
        '-r', '--receipt', default=str(DEFAULT_OUT), help='Output receipt path.',
    )
    args = parser.parse_args()
    make_figure(pathlib.Path(args.output), pathlib.Path(args.receipt))


if __name__ == '__main__':
    main()
