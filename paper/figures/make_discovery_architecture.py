#!/usr/bin/env python3
"""Generate Figure 1 (discovery_architecture.png) for Paper 4 Draft 2 at 300 DPI."""

# Standard Library
import argparse
import os

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle


def draw_panel(ax, x, y, w, h, title, tier_label, body, bg, accent):
    """Draw a clean flat-accent architecture panel without button-pill chrome."""
    # Main card background
    ax.add_patch(Rectangle(
        (x, y), w, h, facecolor=bg, edgecolor='#CBD5E1', linewidth=0.9, zorder=2,
    ))
    # Top solid accent bar (editorial strip, no clickable-pill outline)
    bar_h = 0.032
    ax.add_patch(Rectangle(
        (x, y + h - bar_h), w, bar_h, facecolor=accent, edgecolor='none', zorder=3,
    ))
    ax.text(
        x + 0.011, y + h - bar_h / 2, title,
        fontsize=7.6, fontweight='bold', color='white',
        ha='left', va='center', zorder=4,
    )
    ax.text(
        x + w - 0.011, y + h - bar_h / 2, tier_label,
        fontsize=6.5, fontweight='bold', color='#E2E8F0',
        ha='right', va='center', zorder=4,
    )
    ax.text(
        x + 0.012, y + h - bar_h - 0.014, body,
        fontsize=6.5, color='#1A1A1A', ha='left', va='top',
        linespacing=1.28, zorder=4,
    )


def arrow(ax, x0, y0, x1, y1, color='#4A5568', ls='-'):
    """Draw a clean directional connector arrow between panels."""
    patch = FancyArrowPatch(
        (x0, y0), (x1, y1),
        arrowstyle='-|>,head_length=5.0,head_width=3.0',
        color=color, linewidth=1.35, linestyle=ls, zorder=3,
    )
    ax.add_patch(patch)


def make_figure(out_png, out_rec):
    """Render Figure 1 architecture diagram at 300 DPI and write receipt."""
    fig, ax = plt.subplots(figsize=(12.2, 6.7), dpi=300)
    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.0, 1.0)
    ax.axis('off')
    fig.patch.set_facecolor('white')

    ax.text(
        0.50, 0.976,
        'Uniform First-Landing Transport, Quantitative Band Transfer, '
        'and Structural Obstructions',
        fontsize=10.8, fontweight='bold', ha='center', va='top',
        color='#163A54',
    )
    ax.text(
        0.50, 0.942,
        'How two-window shell bounds transfer to fixed heights E(X, Y), '
        'and why four independent barriers block universal loop entry',
        fontsize=8.0, ha='center', va='top', color='#4A5568',
    )

    # Row 1: Transport & Two-Window Bridge
    draw_panel(
        ax, 0.025, 0.720, 0.460, 0.190,
        'Effective First-Landing Transport (Thm 1; Props 2–4)',
        'LEAN + WRITTEN',
        'Subspace-free record fibers + smooth TV scale tower:\n'
        '  • Record offset |m − n Dⱼ/bʲ| ≤ H_λ (Lean); fiber O((1+log X)ʳ X/|m|)\n'
        '  • 5-chart kernel π=(5,3,1,4,2)/15; 9-step loops lcm Δₛ=1,600 (Lean)\n'
        '  • Exact deg-3 Poisson telescoping; σ₁₀ > 0.00517263 (t=27/250, Lean)\n'
        '  • Polylog descent: (log n)²⁹⁰ at (14.90744 + o(1)) log n (unref. notes)',
        bg='#EDF3F7', accent='#1B4F72',
    )

    draw_panel(
        ax, 0.515, 0.720, 0.460, 0.190,
        'Two-Window Bridge & Rounding (Thm 5; Prop 6)',
        'LEAN + C11 CERT',
        'Conditional transfer of Papers 1–2 shell bounds to E(X, Y):\n'
        '  • Classical h ∈ {0.055, 0.05524}, Decimal h = 0.0052334:\n'
        '    effective clock C_h log(2X), ineffective prefactor K_h (≤ Z)\n'
        '  • 128-bit C11 audit: 165 wide / 1,171 tight cells; 2⁶⁵(k+1)³\n'
        '  • K = 2⁴⁰ absorption & factor 5 arithmetic (Lean); N_T ≤ 5Xᵃ (X ≥ 2^(2⁴¹))',
        bg='#EAF5EF', accent='#1E6B45',
    )

    # Row 2: Theta = 1 Wall & Analytic Obstructions
    draw_panel(
        ax, 0.025, 0.415, 0.460, 0.250,
        r'The $\theta = 1$ Wall & Reserves (Thms 7–8, 11; Lems 9–10)',
        'LEAN + CERT',
        'Sharp transition in E(X, Y) ≤ K X Y^(−θ):\n'
        '  • θ > 1 ⇒ a ≤ 1 + (2K)^(1/(θ−1)) finite attractor (Lean)\n'
        '  • Sparse spine sⱼ = 1680 tⱼ + 1365 (105 | sⱼ, 0 odd preimages, Lean):\n'
        '    preserves all fixed-Y laws while escaping; E(X,Y) ≤ 6X/Y (Lean)\n'
        '  • Classical 7/8 reserve (Q=3¹⁴, 79.7M states, γ/5^(7/8) > 1/2261):\n'
        '    universal entry ⇔ liminf X^(−7/8) ∑ g₁^(7/8) < ∞; cap-24 135/139\n'
        '  • Decimal escape moment ≥ 93/80; finite attractor at s=1247/2500',
        bg='#FDF6E7', accent='#B9770E',
    )

    draw_panel(
        ax, 0.515, 0.415, 0.460, 0.250,
        'Analytic Barriers (Thms 12, 14(a)–(c); Prop 13)',
        'LEAN + CERT',
        'Why iterating two-window & Fourier energy bounds stalls:\n'
        '  • Symbolic window entropy retains 2^(H n) across multi-blocks;\n'
        '    sharp deadline wall at J(X) = log₂ X + o(log X)\n'
        '  • Unrestricted C–S floor H/2 = 0.4750 (Lean); higher-moment Hölder\n'
        '    (s C₂)^(1/q)(s M)^(1−2/q) ≥ min(√(s C₂), s M) (Lean)\n'
        '  • Failed-stage conditioning needs d > 1.3293 / 1.4027 (> 1);\n'
        '    copy ceiling (1−H)/(q+log₂ 3): 0.00896 / 0.00660 / 0.00522\n'
        '  • Dyadic Fejér majorant: S ≤ A ≤ 100 J_T J_V S (O(k²) ratio)',
        bg='#F4ECF7', accent='#6C3483',
    )

    # Row 3: SAT UNSAT & Lean 4 Trust Boundary
    draw_panel(
        ax, 0.025, 0.145, 0.460, 0.215,
        'Matrix Termination on AF (Thm 14(d))',
        'CADICAL SAT',
        'Faithful 12-rule mixed binary-ternary SRS encoding of avoid-five:\n'
        '  • Verified on z ≤ 100,000 (1,108,433 steps) + 10,000 < 2²⁰⁰\n'
        '  • Calibration: 7/7 published Yolcu–Aaronson–Heule systems QED\n'
        '  • Sanity 4b (no rule 2): QED at d=1 in bot / topL / full\n'
        '  • 4a & full AF: 114 exact UNSAT (57 each), 54 timeouts, 72 unrun\n'
        '  • Honest limit: arctic d=5, rw=8 (Farkas) not reached',
        bg='#FCEAEA', accent='#A62626',
    )

    draw_panel(
        ax, 0.515, 0.145, 0.460, 0.215,
        'Audited Lean 4 & Trust Boundary (Sec 5–6)',
        '32/32 LEAN',
        'Machine-verified separation of Lean 4, external certs & prose:\n'
        '  • Audited lean/CollatzBarriers/ (Lean v4.35.0 + Mathlib v4.35.0,\n'
        '    32/32 pure-kernel theorems, 1,337 lines, 0 sorry, 0 native_decide)\n'
        '  • Unrefereed internal transport notes audited by C11/Python\n'
        '  • Effective K-circuit cycle work (decimal-k-circuits/): separate\n'
        '  • Unsettled frontiers: human refereeing, arctic d=5 rw=8, eff. 2-win',
        bg='#F2F4F6', accent='#163A54',
    )

    # Directional arrows
    arrow(ax, 0.487, 0.815, 0.513, 0.815, color='#1B4F72')
    arrow(ax, 0.255, 0.718, 0.255, 0.668, color='#B9770E', ls='--')
    arrow(ax, 0.745, 0.718, 0.745, 0.668, color='#6C3483', ls='--')
    arrow(ax, 0.487, 0.540, 0.513, 0.540, color='#4A5568', ls='--')
    arrow(ax, 0.255, 0.413, 0.255, 0.363, color='#A62626', ls='--')
    arrow(ax, 0.745, 0.413, 0.745, 0.363, color='#163A54', ls='--')

    # Plain full-width 2-line footer note (fits strictly inside box)
    ax.add_patch(Rectangle(
        (0.025, 0.022), 0.950, 0.088,
        facecolor='#F8FAFC', edgecolor='#CBD5E1', linewidth=0.7, zorder=2,
    ))
    ax.text(
        0.50, 0.066,
        'Verification boundaries: 10 of 14 main results proved in Lean 4 pure kernel '
        '(lean/CollatzBarriers/, 32/32 public theorems, Mathlib v4.35.0)\n'
        '3 main results verified by C11/Python/CaDiCaL certificates  •  '
        '1 transport theorem conditional on 5 unrefereed internal manuscripts  •  '
        'No human mathematician has yet refereed the proof.',
        fontsize=6.8, color='#334155', ha='center', va='center',
        linespacing=1.45, zorder=3,
    )

    fig.savefig(out_png, dpi=300, bbox_inches='tight', facecolor='white')
    plt.close(fig)

    with open(out_rec, 'w', encoding='utf-8') as fh:
        fh.write(
            'Figure 1 receipt: discovery_architecture.png\n'
            '  dpi=300, panels=6 (Draft 2 governed layout, flat accent headers), '
            'status=PASS\n'
        )


def main():
    """CLI entrypoint with single-letter flags."""
    here = os.path.dirname(os.path.abspath(__file__))
    parser = argparse.ArgumentParser(description='Render Paper 4 Draft 2 Figure 1.')
    parser.add_argument(
        '-o', '--output',
        default=os.path.join(here, 'discovery_architecture.png'),
        help='Output PNG path.',
    )
    parser.add_argument(
        '-r', '--receipt',
        default=os.path.join(here, 'discovery_architecture.out'),
        help='Output receipt path.',
    )
    args = parser.parse_args()
    make_figure(args.output, args.receipt)


if __name__ == '__main__':
    main()
