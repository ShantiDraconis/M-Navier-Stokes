# Classical regularized direction identities

For C1 omega and eps>0 define m=sqrt(|omega|²+eps²), xi=omega/m. Then d_j m=omega·d_j omega/m and d_j xi=(Id-xi⊗xi)d_j omega/m. The symmetric matrix Id-xi⊗xi has eigenvalues 1 on the orthogonal complement and eps²/m² along omega (at omega=0 it is Id). Consequently |d_j xi|<=|d_j omega|/eps and d_j omega·d_j xi=(|d_j omega|²-(xi·d_j omega)²)/m>=eps²|d_j omega|²/m³>=0.

For C2 omega and compactly supported C1 scalar w, integration by parts gives integral w xi·Delta omega = - integral w sum_j d_j xi·d_j omega - integral sum_j (d_j w) xi·d_j omega. For w=eta² a, d_j w=2 eta a d_j eta+eta² d_j a. This is the classical three-term identity. Nonnegative w yields nonnegative bulk. It does not imply signed far-field cancellation or an eps-uniform gradient bound. The exact repository definition of xiEps must be checked before identifying these formulas with G1; Sobolev extension and admissibility remain open. No Lean build executed.
