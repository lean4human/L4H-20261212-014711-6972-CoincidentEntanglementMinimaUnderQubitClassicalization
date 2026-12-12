# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do initial entanglement and classicalization loss share a minimizer in the Greenberger–Horne–Zeilinger and W superposition?

## Original statement

    For three qubits $A,B,C$, let $\rho_p=|\psi(p)\rangle\langle\psi(p)|$, where
    $$
    |\psi(p)\rangle=\sqrt{p}\,|\mathrm{GHZ}\rangle+\sqrt{1-p}\,|W\rangle,\qquad 0\le p\le1,
    $$
    $$
    |\mathrm{GHZ}\rangle=\frac{|000\rangle+|111\rangle}{\sqrt 2},\qquad
    |W\rangle=\frac{|001\rangle+|010\rangle+|100\rangle}{\sqrt 3}.
    $$
    Classicalize $C$ by an entanglement-breaking channel from a qubit to a qubit, and let $\Delta_E(\rho_p)$ be the least loss of entanglement for such a channel. The authors report numerically that $p=0.4$ minimizes both the initial entanglement and the optimal loss for each of the two measures $E\in\{\mathcal N_{ABC},E_{\mathrm{sq}}\}$.
    
    Explain the coincidence and settle it exactly. For each of the two measures, does $p_\ast=2/5$ satisfy
    $$
    E(\rho_{p_\ast})\le E(\rho_p)
    \qquad\text{and}\qquad
    \Delta_E(\rho_{p_\ast})\le\Delta_E(\rho_p)
    $$
    for every real $p\in[0,1]$? The loss at each parameter uses an attaining measurement and a bound valid for every allowed measurement.

## Source or original work

    Zhen-Peng Xu, Satoya Imai, and Otfried Gühne posed this question in Fate of multiparticle entanglement when one particle becomes classical, in the second arXiv version. See page three, Section Three, subsection A, after Equation Six, with Figure Two and Supplemental Appendix C.

## Definitions and assumptions

    Use the tripartite negativity and the tripartite squashed entanglement from the paper.
    $$
    \mathcal N_{ABC}(\rho)=\sum_{Y\in\{A,B,C\}}\frac{\|\rho^{T_Y}\|_1-1}{2},
    \qquad
    E_{\mathrm{sq}}(\rho)=\frac12\min_{\operatorname{tr}_X\gamma=\rho}
    \bigl[S(AX)+S(BX)+S(CX)-S(ABCX)-2S(X)\bigr].
    $$
    Here $T_Y$ denotes partial transposition on $Y$, $\|\cdot\|_1$ is the trace norm, $\gamma$ is a state extension, and $S$ is the von Neumann entropy in bits.
    
    Observation Two and Supplemental Appendix C reduce the optimization to all orthonormal bases of the complex qubit $C$. Let $P_0,P_1$ be the rank-one projectors of such a basis and encode the two outcomes in orthogonal qubit states. For probabilities $q_i$ and conditional states $\sigma_i$, the reduced optimization is
    $$
    q_i\sigma_i=\operatorname{tr}_C\!\bigl(\rho_p(I_{AB}\otimes P_i)\bigr),
    \qquad
    \Delta_E(\rho_p)=E(\rho_p)-\max_{\{P_0,P_1\}}\sum_{i=0}^1 q_i E(\sigma_i\otimes|0\rangle\langle0|).
    $$
    A zero-probability outcome contributes zero.
    
    For the scalar Lean formulation, $d(p)$ is the determinant of any one-qubit marginal of $\rho_p$, and $h_2$ is the binary entropy in bits.
    $$
    d(p)=\frac{5p^2-4p+8}{36},\qquad
    h_d(x)=h_2\!\left(\frac{1-\sqrt{1-4x}}2\right).
    $$
    The two input entanglements are $3\sqrt{d(p)}$ and $\tfrac32 h_d(d(p))$. The unnormalized conditional state has coefficient matrix
    $$
    M_u=\begin{pmatrix}a u_0+b u_1&b u_0\\ b u_0&a u_1\end{pmatrix},
    \qquad a=\sqrt{p/2},\quad b=\sqrt{(1-p)/3}.
    $$
    Here $u=(u_0,u_1)$ is the measurement bra. With $w_u=\operatorname{tr}(M_uM_u^\dagger)$ and $D_u=|\det M_u|^2$, the two contributions of this outcome to retained entanglement are $2\sqrt{D_u}$ and $w_u h_d(D_u/w_u^2)$, with the latter defined as zero at $w_u=0$. The outcome contributions are added for the two orthonormal bras.
