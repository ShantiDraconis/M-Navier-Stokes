import G1.K4SignedCZRefutation

noncomputable section
open MeasureTheory Metric
namespace G1Audit.AngularWitnessExact

def farCenter : Point3 := EuclideanSpace.single (0 : Fin 3) 4
def farBall : Set Point3 := Metric.ball farCenter 1
noncomputable def farMag : ScalarField3 := farBall.indicator (fun _ => 1)
def unitKernel : StrainKernelData := ⟨fun _ => 1⟩
def unitContract : SignedDirectionContraction := ⟨fun _ _ => 1⟩
def oneR : ℝ := 1
theorem oneR_pos : 0 < oneR := by norm_num [oneR]

lemma norm_farCenter : ‖farCenter‖ = 4 := by
  simp [farCenter, EuclideanSpace.single, PiLp.norm_single]

lemma separated {x y : Point3} (hx : x ∈ Metric.ball 0 1) (hy : y ∈ farBall) :
    1 ≤ ‖y - x‖ := by
  have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hy' : ‖y - farCenter‖ < 1 := by
    simpa [farBall, Metric.mem_ball, dist_eq_norm] using hy
  have h1 : ‖farCenter‖ ≤ ‖farCenter - y‖ + ‖y‖ := by
    simpa [sub_add_cancel] using (norm_add_le (farCenter-y) y)
  have h2 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
    simpa [sub_add_cancel] using (norm_add_le (y-x) x)
  rw [norm_sub_rev] at h1
  rw [norm_farCenter] at h1
  linarith

lemma integrand_eq {x : Point3} (hx : x ∈ Metric.ball 0 1) (y : Point3) :
    farRegionIntegrand unitKernel unitContract ⟨x, oneR, oneR_pos⟩
      (fun _ => (0 : Point3)) farMag (fun _ => 1) y = farMag y := by
  by_cases hy : y ∈ farBall
  · have h := separated hx hy
    simp [farRegionIntegrand, oneR, signedFarIntegrand, unitKernel, unitContract, h]
  · simp [farRegionIntegrand, signedFarIntegrand, unitKernel, unitContract, farMag, hy]

lemma positiveBall (x : Point3) : 0 < (volume (Metric.ball x 1)).toReal := by
  exact ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume x (by norm_num)))
    (ne_of_lt measure_ball_lt_top)

lemma constant_far {x : Point3} (hx : x ∈ Metric.ball 0 1) :
    signedFarFieldAt unitKernel unitContract oneR oneR_pos
      (fun _ => (0 : Point3)) farMag (fun _ => 1) x = (volume farBall).toReal := by
  unfold signedFarFieldAt signedFarFieldIntegral
  rw [show farRegionIntegrand unitKernel unitContract ⟨x,oneR,oneR_pos⟩
      (fun _ => (0 : Point3)) farMag (fun _ => 1) = farMag from funext (integrand_eq hx)]
  exact integral_indicator_one measurableSet_ball

theorem actual_angular_witness : AngularBlindCounterexampleWitness := by
  refine ⟨unitKernel, unitContract, 0, oneR, oneR_pos, 0, farMag, (fun _ => 1), 1, by norm_num, by norm_num [oneR], ?_⟩
  unfold FarFieldSqAvg localBallSqIntegral
  have hh : (∫ x in Metric.ball (0 : Point3) 1,
      (signedFarFieldAt unitKernel unitContract oneR oneR_pos
        (fun _ => (0 : Point3)) farMag (fun _ => 1) x)^2) =
        ∫ _x in Metric.ball (0 : Point3) 1, ((volume farBall).toReal)^2 := by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    exact congrArg (fun z : ℝ => z^2) (constant_far hx)
  rw [hh, setIntegral_const]
  have hpos : 0 < (volume farBall).toReal := positiveBall farCenter
  have hball : 0 < ballVolume 1 (0 : Point3) := positiveBall 0
  have hnum : 0 < (volume (Metric.ball (0 : Point3) 1)).toReal * ((volume farBall).toReal)^2 :=
    mul_pos (positiveBall 0) (sq_pos_of_pos hpos)
  apply div_pos
  · simpa [Measure.real, smul_eq_mul] using hnum
  · exact hball

theorem weak_domination_refuted :
    ∃ (Kdata : StrainKernelData) (D : SignedDirectionContraction)
      (center : Point3) (rho : ℝ) (hrho : 0 < rho)
      (v : Point3) (mag phi : ScalarField3) (r : ℝ),
        0 < r ∧ r ≤ rho ∧
        FarFieldSqAvg Kdata D center rho hrho (fun _ => v) mag phi r >
          (directionalOscillation (fun _ => v) center r) ^ 2 :=
  angular_blind_witness_refutes_single_oscillation_domination actual_angular_witness

#print axioms actual_angular_witness
#print axioms weak_domination_refuted
end G1Audit.AngularWitnessExact
