# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Han–Liu conjecture on phase retrievability of twirling channels (finite groups)

## Original statement

    Let $G$ be a finite group and let $\pi=\bigoplus_{i=1}^d (I_{m_i}\otimes\pi_i)$ act on $H=\bigoplus_{i=1}^d(\mathbb C^{m_i}\otimes H_i)$. The $\pi_i\colon G\to U(H_i)$ are pairwise inequivalent irreducible unitary representations. Each $H_i$ is a nonzero finite-dimensional complex Hilbert space, and each multiplicity $m_i$ is positive.
    
    For every nonnegative integer $k$ with $\mathcal I_k\le d<\mathcal I_{k+1}$, does the following equality hold?
    $$
    \operatorname{pr}(\Phi_\pi)=\max\{\beta(\Phi_\pi),k\}.
    $$

## Source or original work

    Deguang Han and Kai Liu, Zero-Error Correctibility and Phase Retrievability for Twirling Channels, arXiv:2311.16349v1 (27 November 2023). Section 5, p. 13 (PDF p. 13), final unnumbered Conjecture immediately before References. The Lean target takes the finite-group specialization.

## Definitions and assumptions

    The twirling channel is
    $$
    \Phi_\pi(X)=\frac{1}{|G|}\sum_{g\in G}\pi(g)X\pi(g)^*.
    $$
    Its phase-retrievability index $\operatorname{pr}(\Phi_\pi)$ is the largest complex dimension of a subspace $M\subseteq H$ such that for all $x,y\in M$, $\Phi_\pi(xx^*)=\Phi_\pi(yy^*)$ implies $xx^*=yy^*$. The number $\beta(\Phi_\pi)$ is the largest complex dimension of a quantum code for the channel. A subspace is a quantum code exactly when its orthogonal projection $P$ satisfies $P\pi(g)^*\pi(h)P=c_{g,h}P$ for some scalars $c_{g,h}$ and every $g,h\in G$. The number $\mathcal I_k$ is the least length $N$ of a frame $(f_j)_{j=1}^N$ in $\mathbb C^k$ such that equality of all magnitudes $|\langle x,f_j\rangle|=|\langle y,f_j\rangle|$ implies $xx^*=yy^*$ for every $x,y\in\mathbb C^k$.
