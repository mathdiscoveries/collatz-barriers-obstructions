#!/usr/bin/env python3
"""Generate Figure 4 (obstructions_and_termination.png) for Paper 4 Draft 2 at 300 DPI."""

# Standard Library
import argparse
import os

# Third Party
import matplotlib
matplotlib.use('Agg')
from matplotlib.colors import ListedColormap
from matplotlib.patches import Patch
import matplotlib.pyplot as plt
import numpy as np


def make_figure(out_png, out_rec):
    """Render two-panel Figure 4 at 300 DPI and write receipt."""
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.2, 3.75), dpi=300,
        gridspec_kw={'width_ratios': [1.0, 1.22]},
    )
    fig.patch.set_facecolor('white')

    # --- Panel (a): Failed-stage conditioning extra-saving ceiling ---
    qs = np.array([4, 6, 8])
    extra_ceil = np.array([0.0089606, 0.0065979, 0.0052212])

    x_pos = np.arange(len(qs))
    bars = ax1.bar(
        x_pos, extra_ceil * 1e3, width=0.50,
        color=['#1B4F72', '#6C3483', '#1E6B45'],
        edgecolor='#163A54', linewidth=0.7, zorder=3,
    )
    ec_lbls = ['< 0.008961', '< 0.006598', '< 0.005222']
    ld_lbls = ['0.1791', '0.1319', '0.1044']
    for bar, ec_l, ld_l in zip(bars, ec_lbls, ld_lbls):
        ax1.text(
            bar.get_x() + bar.get_width() / 2,
            bar.get_height() + 0.25,
            f'{ec_l}\n' + r'($\delta <$' + f' {ld_l})',
            ha='center', va='bottom', fontsize=8.3, fontweight='bold',
            color='#1A1A1A', zorder=5,
        )
    ax1.axhline(
        5.1955, color='#B9770E', linestyle='--', linewidth=1.7,
        label=r'Two-window gain $\approx 0.0051955$ (Paper 1)', zorder=4,
    )
    ax1.set_xticks(x_pos)
    ax1.set_xticklabels([f'$q = {q}$ copies' for q in qs], fontsize=9.4)
    ax1.tick_params(axis='y', labelsize=8.8)
    ax1.set_ylim(0.0, 16.0)
    ax1.set_ylabel(
        r'Ceiling $(1-H)/(q+\log_2 3)$ ($\times 10^{-3}$)',
        fontsize=9.4,
    )
    ax1.set_title(
        '(a) Copy-Count Ceiling & Conditioning Wall',
        fontsize=10.4, fontweight='bold', color='#163A54', pad=6,
    )
    ax1.grid(True, axis='y', linestyle=':', alpha=0.5, zorder=0)
    ax1.legend(loc='upper right', fontsize=8.0, framealpha=0.95)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    ax1.text(
        1.36, 11.4,
        'Conditioning after 1 failed stage:\n'
        r'• $\eta = 0.05$, $\delta = 0.1318 \Rightarrow d > 1.3293$' '\n'
        r'• 2nd $h = 0.0548647 \Rightarrow d > 1.4027$' '\n'
        r'Impossible since $d \leq 1$ on $2^p$ cells',
        fontsize=7.3, color='#A62626', ha='center', va='center',
        bbox=dict(
            boxstyle='square,pad=0.28', facecolor='#FCEAEA',
            edgecolor='#A62626', linewidth=0.9, alpha=0.95,
        ),
        zorder=5,
    )

    # --- Panel (b): Bounded SAT termination grid on full AF (4c) ---
    rows_4c = [
        'UUUUUUUUUUTTTTT-TT--',
        'UUUUUUU-UTT-TTT-T---',
        'UUUUUUUUUUTTTTT-TT--',
        'UUUUUUU-UTT-TTT-T---',
        'UUUUUUUUUUUUU---T---',
        'UUUUUU--UU----------',
    ]
    cmap_code = {'U': 0, 'T': 1, '-': 2}
    grid = np.array([[cmap_code[ch] for ch in row] for row in rows_4c])
    cmap = ListedColormap(['#1B4F72', '#D49B1A', '#E2E8F0'])

    ax2.imshow(grid, cmap=cmap, aspect='auto', vmin=0, vmax=2, zorder=2)
    for r in range(7):
        ax2.axhline(r - 0.5, color='white', linewidth=1.1, zorder=3)
    for c in range(21):
        lw = 2.0 if c % 4 == 0 else 0.7
        col = '#163A54' if c % 4 == 0 else 'white'
        ax2.axvline(c - 0.5, color=col, linewidth=lw, zorder=3)

    for r in range(6):
        for c in range(20):
            ch = rows_4c[r][c]
            txt_c = 'white' if ch == 'U' else '#1A1A1A'
            ax2.text(
                c, r, ch, ha='center', va='center',
                fontsize=7.9, fontweight='bold', color=txt_c, zorder=4,
            )

    row_labels = [
        'bot (nat rw 2–5)', 'bot (arc rw 3–6)',
        'topL (nat rw 2–5)', 'topL (arc rw 3–6)',
        'full (nat rw 2–5)', 'full (arc rw 3–6)',
    ]
    ax2.set_yticks(np.arange(6))
    ax2.set_yticklabels(row_labels, fontsize=8.8)
    ax2.set_xticks([1.5, 5.5, 9.5, 13.5, 17.5])
    ax2.set_xticklabels([f'$d = {d}$' for d in range(1, 6)], fontsize=9.4)
    ax2.set_xlabel(
        r'Dimension $d$ (4 widths/block; '
        r'4c: 57 U, 27 T, 36 unrun; 4a: totals only)',
        fontsize=9.0,
    )
    ax2.set_title(
        '(b) Bounded SAT Matrix-Termination Grid on Full AF (120 Cells)',
        fontsize=10.3, fontweight='bold', color='#163A54', pad=6,
    )
    leg_handles = [
        Patch(
            facecolor='#1B4F72', edgecolor='#163A54',
            label='U: solver-reported UNSAT (57)',
        ),
        Patch(
            facecolor='#D49B1A', edgecolor='#163A54',
            label='T: timeout (27)',
        ),
        Patch(
            facecolor='#E2E8F0', edgecolor='#4A5568',
            label='-: not run (36)',
        ),
    ]
    ax2.legend(
        handles=leg_handles, loc='lower center', bbox_to_anchor=(0.5, -0.38),
        ncol=3, fontsize=8.3, framealpha=0.95,
    )

    fig.tight_layout(w_pad=1.2)
    fig.savefig(out_png, dpi=300, bbox_inches='tight', facecolor='white')
    plt.close(fig)

    flat = ''.join(rows_4c)
    assert (flat.count('U'), flat.count('T'), flat.count('-')) == (57, 27, 36)
    with open(out_rec, 'w', encoding='utf-8') as fh:
        fh.write(
            'Figure 4 receipt: obstructions_and_termination.png\n'
            '  dpi=300, grid_4c=(57U, 27T, 36-), '
            'extra_ceil=(0.0089606, 0.0065979, 0.0052212), status=PASS\n'
        )


def main():
    """CLI entrypoint with single-letter flags."""
    here = os.path.dirname(os.path.abspath(__file__))
    parser = argparse.ArgumentParser(description='Render Paper 4 Draft 2 Figure 4.')
    parser.add_argument(
        '-o', '--output',
        default=os.path.join(here, 'obstructions_and_termination.png'),
        help='Output PNG path.',
    )
    parser.add_argument(
        '-r', '--receipt',
        default=os.path.join(here, 'obstructions_and_termination.out'),
        help='Output receipt path.',
    )
    args = parser.parse_args()
    make_figure(args.output, args.receipt)


if __name__ == '__main__':
    main()
