# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Manna–Mandal–Tura Conjecture 13.9 on the Master-Identity Criterion for Threshold Graphs (Degree Matrix Case)

## Original statement

    The master-identity criterion proposes that a graph matrix is always integral and spectrally determines connected threshold graphs exactly when it has an affine expression in the ordinary Laplacian and the all-ones matrix. Does this criterion hold for the diagonal degree matrix \(\operatorname{Deg}(G)\)?
    
    More precisely, are the following two assertions equivalent?
    
    1. For every finite connected threshold graph \(G\), all eigenvalues of \(\operatorname{Deg}(G)\) are integers. Whenever two finite connected threshold graphs \(G\) and \(H\) have equal degree-matrix spectra with multiplicities, they are isomorphic.
    2. For every finite connected threshold graph \(G\), there exist real scalars \(\alpha,\beta,\gamma\) such that
       \[
       \operatorname{Deg}(G)=\alpha L(G)+\beta J+\gamma I.
       \]
       The scalars may depend on \(G\).

## Source or original work

    Pallabi Manna, Santanu Mandal, and Fernando C. Tura. The Spectral Theory of Threshold Graphs: A Survey. arXiv:2610.22838v1 (2026). §13.4, Conjecture 13.9 (Master-identity criterion), printed and PDF p. 18, specialized to the diagonal degree matrix defined in §2, p. 4. The creation rule is in §1, pp. 1–2, and the connected-graph convention is in §2, p. 4.

## Definitions and assumptions

    All graphs are finite, simple and undirected. A threshold graph is obtained, up to isomorphism, by starting with one vertex and repeatedly adjoining either an isolated vertex or a vertex adjacent to all existing vertices. Write \(\operatorname{Deg}(G)=\operatorname{diag}(\deg_G(v):v\in V(G))\), \(L(G)=\operatorname{Deg}(G)-A(G)\) for the ordinary Laplacian with adjacency matrix \(A(G)\), \(J\) for the all-ones matrix and \(I\) for the identity matrix. The spectrum of the real diagonal degree matrix is the multiset of real roots of its characteristic polynomial. The two graphs in the spectral assertion may have different vertex sets.
