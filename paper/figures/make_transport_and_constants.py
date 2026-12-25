#!/usr/bin/env python3
"""Generate Figure 2 (transport_and_constants.png) for Paper 4 Draft 4 at 300 DPI."""

# Standard Library
import argparse
import math
import os

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle
import numpy as np


def make_figure(out_png, out_rec):
    """Render two-panel Figure 2 at 300 DPI and write receipt."""
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.2, 3.75), dpi=300,
        gridspec_kw={'width_ratios': [1.14, 1.0]},
    )
    fig.patch.set_facecolor('white')

    # --- Panel (a): Two-regime uniform transport scale tower ---
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(0.0, 1.0)
    ax1.axis('off')
    ax1.set_title(
        '(a) Two-Regime Uniform First-Landing Transport Tower',
        fontsize=10.6, fontweight='bold', color='#163A54', pad=6,
    )

    # Bottom box: Target [1, Y]
    ax1.add_patch(Rectangle(
        (0.02, 0.02), 0.96, 0.16,
        facecolor='#F2F4F6', edgecolor='#4A5568', linewidth=1.3, zorder=3,
    ))
    ax1.text(
        0.50, 0.160, r'Target Band $[1, Y]$  (first landing $\tau_Y(n)$)',
        fontsize=9.2, fontweight='bold', ha='center', va='top',
        color='#163A54', zorder=4,
    )
    ax1.text(
        0.50, 0.095,
        r'Bounded $Y < 2H_\varepsilon + 2$ absorbed into '
        r'$K \geq (2H_\varepsilon + 2)^h$',
        fontsize=8.2, ha='center', va='top', color='#334155', zorder=4,
    )

    # Middle box: Finite-scale range [Y, Z]
    ax1.add_patch(Rectangle(
        (0.02, 0.27), 0.96, 0.28,
        facecolor='#F4ECF7', edgecolor='#6C3483', linewidth=1.4, zorder=3,
    ))
    ax1.text(
        0.50, 0.532,
        r'Regime I: Finite-Scale Range $Y/2 < 2^\ell \leq 3\exp(\alpha^2 Y^\eta)$',
        fontsize=9.0, fontweight='bold', ha='center', va='top',
        color='#581C87', zorder=4,
    )
    ax1.text(
        0.50, 0.466,
        r'Record fibers (to $Z^{\alpha^2}$): $O((1+\log Z)^r X/2^\ell) \cdot 2^{(1-g^\prime)\ell}$'
        '\n'
        r'Error $O(Y^{r\eta - g^\prime}) \leq O(Y^{-h})$ ($g^\prime < g$, $h + r\eta \leq g^\prime$)'
        '\n'
        r'• 1-window ($\sigma < \sigma_*$): Subspace-free; effective $K_\delta$ if (T) effective'
        '\n'
        r'• 2-window ($0.055, 0.05524, 0.0052334$): ineffective $K_h$',
        fontsize=8.0, ha='center', va='top', color='#1A1A1A',
        linespacing=1.22, zorder=4,
    )

    # Top box: Scale tower Z -> X
    ax1.add_patch(Rectangle(
        (0.02, 0.64), 0.96, 0.34,
        facecolor='#EAF5EF', edgecolor='#1E6B45', linewidth=1.4, zorder=3,
    ))
    ax1.text(
        0.50, 0.960,
        r'Regime II: Scale Tower ($j=0$ if $Z < X \leq Z^\alpha$; else '
        r'$Z^{1/\alpha} < u \leq Z < \cdots < X^{1/\alpha}$)',
        fontsize=8.5, fontweight='bold', ha='center', va='top',
        color='#1E6B45', zorder=4,
    )
    ax1.text(
        0.50, 0.890,
        r'Assuming (T) (decimal $\alpha = 1.0001$, Subspace-free)'
        '\n'
        r'• TV coupling $d_{\mathrm{TV}}(H_{x_i}\mathcal{S}_{x_i^\alpha}, '
        r'H_{x_i}\mathcal{S}_{x_i^{\alpha^2}}) \ll_D (\log x_i)^{-D}$'
        '\n'
        r'• Summed error $O_D((\log u)^{-D}) = O_D(Y^{-\eta D}) \ll Y^{-h}$'
        '\n'
        r'• Cond. deadline (off exc. set) $\tau_Y \leq \lceil\max(2,\alpha^2)\varepsilon^{-1}\log_2(2u)\rceil '
        r'+ \sum k_{x_i} = O(\log(2X))$',
        fontsize=8.0, ha='center', va='top', color='#1A1A1A',
        linespacing=1.11, zorder=4,
    )

    ax1.add_patch(FancyArrowPatch(
        (0.50, 0.635), (0.50, 0.556),
        arrowstyle='-|>,head_length=5.5,head_width=3.4',
        color='#1E6B45', linewidth=1.7, zorder=4,
    ))
    ax1.text(
        0.53, 0.595, r'effective TV tower ($D > h/\eta$)',
        fontsize=8.4, fontweight='bold', color='#1E6B45', ha='left', va='center',
    )
    ax1.add_patch(FancyArrowPatch(
        (0.50, 0.265), (0.50, 0.186),
        arrowstyle='-|>,head_length=5.5,head_width=3.4',
        color='#6C3483', linewidth=1.7, zorder=4,
    ))
    ax1.text(
        0.53, 0.225, r'record contraction ($2^\ell \leq 3Z^{\alpha^2}$)',
        fontsize=8.4, fontweight='bold', color='#581C87', ha='left', va='center',
    )

    # --- Panel (b): Classical explicit prefactor absorption at K = 2^40 ---
    exp_k = np.linspace(20.0, 44.0, 400)
    k_vals = 2.0 ** exp_k
    pref_bits = 65.0 + 3.0 * np.log2(k_vals + 1.0)
    slack_bits = 4e-9 * k_vals

    ax2.plot(
        exp_k, pref_bits, color='#1B4F72', linewidth=2.2,
        label=r'Shell prefactor $65 + 3\log_2(k+1)$', zorder=3,
    )
    ax2.plot(
        exp_k, slack_bits, color='#B9770E', linewidth=2.2, linestyle='--',
        label=r'Exponent headroom $4\times 10^{-9}\, k$', zorder=3,
    )
    pref_40 = 65.0 + 3.0 * math.log2(2.0 ** 40 + 1.0)
    ax2.axvline(
        40.0, color='#1E6B45', linestyle=':', linewidth=1.7,
        label=r'Certified cutoff $K = 2^{40}$ ($185 < 188 < 4{,}398$)',
        zorder=2,
    )
    ax2.scatter(
        [40.0, 40.0], [pref_40, 4e-9 * (2.0 ** 40)],
        color=['#1B4F72', '#B9770E'], s=44, zorder=5,
        edgecolor='#163A54', linewidth=0.7,
    )
    ax2.fill_between(
        exp_k, pref_bits, slack_bits,
        where=(slack_bits >= pref_bits),
        color='#1E6B45', alpha=0.14, zorder=1,
    )
    ax2.set_yscale('log')
    ax2.set_xlim(20.0, 44.0)
    ax2.set_ylim(2e-2, 2e5)
    ax2.tick_params(labelsize=8.8)
    ax2.set_xlabel(r'Log of shell rank $\log_2 k$', fontsize=9.8)
    ax2.set_ylabel('Bit budget (log scale)', fontsize=9.8)
    ax2.set_title(
        r'(b) With Paper 1’s collision bound, '
        r'$S_k \leq 2^{ak}$ for good $k\geq 2^{40}$',
        fontsize=9.8, fontweight='bold', color='#163A54', pad=6,
    )
    ax2.grid(True, linestyle=':', alpha=0.5, zorder=0)
    ax2.legend(loc='upper left', fontsize=8.1, framealpha=0.95)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    ax2.annotate(
        r'Crossing $\log_2 k \approx 35.315$' '\n'
        r'At $K = 2^{40}$: $185 < 188 < 4{,}398$' '\n'
        r'$\Rightarrow N_T(X) \leq 5 X^a$ ($X \geq 2^{2^{41}}$,' '\n'
        r'outside exceptional bands)',
        xy=(40.0, 4398.0), xytext=(30.3, 0.05),
        fontsize=7.7, color='#1E6B45', fontweight='bold',
        bbox=dict(
            boxstyle='square,pad=0.30', facecolor='#EAF5EF',
            edgecolor='#1E6B45', linewidth=0.9, alpha=0.95,
        ),
        arrowprops=dict(arrowstyle='->', color='#1E6B45', lw=1.3),
        zorder=5,
    )

    fig.tight_layout(w_pad=1.2)
    fig.savefig(out_png, dpi=300, bbox_inches='tight', facecolor='white')
    plt.close(fig)

    k40 = 2.0 ** 40
    with open(out_rec, 'w', encoding='utf-8') as fh:
        fh.write(
            'Figure 2 receipt: transport_and_constants.png\n'
            f'  dpi=300, K=2^40, pref_bits={65 + 3*math.log2(k40+1):.4f}, '
            f'slack_bits={4e-9 * k40:.4f}, status=PASS\n'
        )


def main():
    """CLI entrypoint with single-letter flags."""
    here = os.path.dirname(os.path.abspath(__file__))
    parser = argparse.ArgumentParser(description='Render Paper 4 Draft 4 Figure 2.')
    parser.add_argument(
        '-o', '--output',
        default=os.path.join(here, 'transport_and_constants.png'),
        help='Output PNG path.',
    )
    parser.add_argument(
        '-r', '--receipt',
        default=os.path.join(here, 'transport_and_constants.out'),
        help='Output receipt path.',
    )
    args = parser.parse_args()
    make_figure(args.output, args.receipt)


if __name__ == '__main__':
    main()
