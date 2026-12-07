# A2.2 recurrence audit

The target CampanatoFromWeightedTarget I Jr JrHalf has free real arguments Jr and JrHalf. For any fixed inhabitant I, set Jr=0 and JrHalf=I.scaling.A * I.scaling.ratio + 1. The target reduces to b+1 <= b, impossible. Thus the unrestricted universal target is false whenever I is inhabited. This is a statement about the harness, not a counterexample to NSE.

Required repair: define J from the actual field and scale; derive the one-step estimate from the weighted identity and signed cancellation. Also link I.cancellation.farValue to I.signedFar.value and I.closure's constant to the intended estimate. Do not assume the target.

Conditional arithmetic lemma: if J(n+1) <= gamma J(n) + B*2^(-n), 0<=gamma<1/2, B>=0, then J(n) <= K*2^(-n) for K=max(J(0), 2*B/(1-2*gamma)). Proof: K>=J(0), K*(1/2-gamma)>=B. Induction gives J(n+1)<= (gamma*K+B)*2^(-n)<=K*2^(-(n+1)). This closes only the arithmetic iteration on paper; the analytic recurrence and Lean verification remain open.

OPEN_MATH=true; OPEN_BRIDGE=true. No build executed.
