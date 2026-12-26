import G1.RieszCancellationExact
import G1.AngularWitnessExact
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
open MeasureTheory Metric Set
open scoped RealInnerProductSpace
namespace G1Audit
open AngularWitnessExact

def negContract : SignedDirectionContraction := ⟨fun _ _ => -1⟩
lemma farCenter_eq : farCenter = (4 : ℝ) • k4e0 := by
  ext i
  simp [farCenter,k4e0,EuclideanSpace.single,PiLp.single_apply]

lemma farCenter_inner : inner ℝ k4e0 farCenter = 4 := by
  rw [farCenter_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, k4e0_norm]
  norm_num

lemma num_bound {x y : Point3} (hx : x ∈ ball 0 1) (hy : y ∈ farBall) :
    2 ≤ -inner ℝ k4e0 (x-y) := by
  have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball,dist_eq_norm] using hx
  have hy' : ‖y-farCenter‖ < 1 := by simpa [farBall,Metric.mem_ball,dist_eq_norm] using hy
  have h1 := rieszScalarKernel_numerator_bound x
  have h2 := rieszScalarKernel_numerator_bound (y-farCenter)
  rw [inner_sub_right, farCenter_inner] at h2
  have hn1 := le_abs_self (inner ℝ k4e0 x)
  have hn2 := neg_le_abs (inner ℝ k4e0 y - 4)
  rw [inner_sub_right]
  linarith

lemma norm_bound {x y : Point3} (hx : x ∈ ball 0 1) (hy : y ∈ farBall) :
    ‖x-y‖ ≤ 6 := by
  have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball,dist_eq_norm] using hx
  have hy' : ‖y-farCenter‖ < 1 := by simpa [farBall,Metric.mem_ball,dist_eq_norm] using hy
  have h1 := norm_sub_le x y
  have h2 : ‖y‖ ≤ ‖y-farCenter‖ + ‖farCenter‖ := by
    simpa using norm_add_le (y-farCenter) farCenter
  rw [norm_farCenter] at h2
  linarith

lemma lower_kernel {x y : Point3} (hx : x ∈ ball 0 1) (hy : y ∈ farBall) :
    1/648 ≤ -rieszScalarKernel (x-y) := by
  have hsep := separated hx hy
  rw [norm_sub_rev] at hsep
  have hn : 0 < ‖x-y‖ := by linarith
  have hu := norm_bound hx hy
  have hnum := num_bound hx hy
  have hp : ‖x-y‖^4 ≤ (6:ℝ)^4 := by gcongr
  rw [rieszScalarKernel, ← neg_div, le_div_iff₀ (pow_pos hn _)]
  linarith

lemma upper_kernel {x y : Point3} (hx : x ∈ ball 0 1) (hy : y ∈ farBall) :
    -rieszScalarKernel (x-y) ≤ 1 := by
  have hsep := separated hx hy
  rw [norm_sub_rev] at hsep
  have hn : 0 < ‖x-y‖ := by linarith
  have hp : 1 ≤ ‖x-y‖^3 := one_le_pow₀ hsep
  exact (neg_le_abs _).trans <| (riesz_size _ (norm_pos_iff.mp hn)).trans <|
    (div_le_one (pow_pos hn _)).2 hp

lemma integrable_kernel_on {x : Point3} (hx : x ∈ ball 0 1) :
    IntegrableOn (fun y => -rieszScalarKernel (x-y)) farBall := by
  apply IntegrableOn.mono_set (t:=closedBall farCenter 1) _ ball_subset_closedBall
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall farCenter 1)
  intro y hy
  have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball,dist_eq_norm] using hx
  have hy' : ‖y-farCenter‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hy
  have hxy : x-y ≠ 0 := by
    intro h
    have h1 := norm_add_le (farCenter-y) y
    have hh : x=y := sub_eq_zero.mp h
    rw [←hh, sub_add_cancel, norm_farCenter, norm_sub_rev] at h1
    rw [← hh] at hy'
    linarith
  exact ((riesz_derivative _ hxy).continuousAt.comp (continuousAt_const.sub continuousAt_id)).neg.continuousWithinAt

lemma integrand_riesz_eq {x : Point3} (hx : x ∈ ball 0 1) (y : Point3) :
    farRegionIntegrand rieszScalarKernelData negContract ⟨x,oneR,oneR_pos⟩
      (fun _ => k4e0) (fun _ => 1) farMag y =
       farBall.indicator (fun y => -rieszScalarKernel (x-y)) y := by
  by_cases hy : y ∈ farBall
  · have h := separated hx hy
    simp [farRegionIntegrand, oneR, signedFarIntegrand, rieszScalarKernelData,negContract,farMag,hy,h]
  · simp [farRegionIntegrand,signedFarIntegrand,rieszScalarKernelData,negContract,farMag,hy]

lemma integral_signed_eq {x : Point3} (hx : x ∈ ball 0 1) :
    signedFarFieldAt rieszScalarKernelData negContract oneR oneR_pos
      (fun _ => k4e0) (fun _ => 1) farMag x =
      (∫ y in farBall, -rieszScalarKernel (x-y)) := by
  unfold signedFarFieldAt signedFarFieldIntegral
  rw [show farRegionIntegrand rieszScalarKernelData negContract ⟨x,oneR,oneR_pos⟩
      (fun _ => k4e0) (fun _ => 1) farMag =
        farBall.indicator (fun y => -rieszScalarKernel (x-y)) from funext (integrand_riesz_eq hx)]
  exact integral_indicator measurableSet_ball

lemma field_integrable :
    FarFieldIntegrable rieszScalarKernelData negContract ⟨0,oneR,oneR_pos⟩
      (fun _ => k4e0) (fun _ => 1) farMag := by
  unfold FarFieldIntegrable
  rw [show farRegionIntegrand rieszScalarKernelData negContract ⟨0,oneR,oneR_pos⟩
       (fun _ => k4e0) (fun _ => 1) farMag =
       farBall.indicator (fun y => -rieszScalarKernel (0-y)) from funext (integrand_riesz_eq (by simp))]
  exact (integrable_indicator_iff measurableSet_ball).2 (integrable_kernel_on (by simp))

lemma tail_control : FarFieldTailControl farMag := by
  constructor
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall farCenter 1)
  intro y hy
  apply ball_subset_closedBall
  by_contra hn
  exact hy (by simp [farMag, farBall, hn])

def localValue (x : Point3) : ℝ :=
  ∫ y in farBall, -rieszScalarKernel (x-y)

lemma localValue_lower {x : Point3} (hx : x ∈ ball 0 1) :
    (volume farBall).toReal / 648 ≤ localValue x := by
  have h := setIntegral_mono_on
      (integrableOn_const (C := (1/648:ℝ)) (ne_of_lt measure_ball_lt_top))
      (integrable_kernel_on hx) measurableSet_ball (fun y hy => lower_kernel hx hy)
  simpa [localValue,farBall,setIntegral_const,Measure.real,smul_eq_mul,div_eq_mul_inv,mul_comm] using h

lemma localValue_upper {x : Point3} (hx : x ∈ ball 0 1) :
    localValue x ≤ (volume farBall).toReal := by
  have h := setIntegral_mono_on (integrable_kernel_on hx)
      (integrableOn_const (C := (1:ℝ)) (ne_of_lt measure_ball_lt_top))
      measurableSet_ball (fun y hy => upper_kernel hx hy)
  simpa [localValue,setIntegral_const,Measure.real,smul_eq_mul] using h

lemma localValue_measurable : Measurable localValue := by
  have hm : Measurable (fun p : Point3 × Point3 => -rieszScalarKernel (p.1-p.2)) :=
    (riesz_measurable.comp (measurable_fst.sub measurable_snd)).neg
  have ht := hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict farBall)
  exact ht.measurable

theorem quantitative_far_lower :
    ((volume farBall).toReal / 648)^2 ≤ FarFieldSqAvg rieszScalarKernelData negContract 0 oneR oneR_pos
      (fun _ => k4e0) (fun _ => 1) farMag 1 := by
  unfold FarFieldSqAvg localBallSqIntegral
  have heq : (∫ x in ball (0 : Point3) 1,
      (signedFarFieldAt rieszScalarKernelData negContract oneR oneR_pos
        (fun _ => k4e0) (fun _ => 1) farMag x)^2) =
      ∫ x in ball (0 : Point3) 1, (localValue x)^2 := by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    exact congrArg (fun z : ℝ => z^2) (integral_signed_eq hx)
  rw [heq]
  have hfpos : 0 < (volume farBall).toReal := positiveBall farCenter
  let M : ℝ := (volume farBall).toReal
  have hM : 0 < M := hfpos
  have hInt : IntegrableOn (fun x => (localValue x)^2) (ball (0:Point3) 1) := by
    apply Integrable.mono' (integrableOn_const (C := M^2) (ne_of_lt measure_ball_lt_top))
    · exact (localValue_measurable.pow_const _).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have h1 := localValue_lower hx
      have h2 := localValue_upper hx
      have hl : 0 ≤ localValue x := by linarith
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      gcongr
  have hlo : (∫ x in ball (0 : Point3) 1, (M/648)^2) ≤
      ∫ x in ball (0 : Point3) 1, (localValue x)^2 := by
    apply setIntegral_mono_on (integrableOn_const (ne_of_lt measure_ball_lt_top)) hInt measurableSet_ball
    intro x hx
    have h := localValue_lower hx
    gcongr
  rw [le_div_iff₀ (show 0 < ballVolume 1 (0 : Point3) from positiveBall 0)]
  rw [setIntegral_const,Measure.real,smul_eq_mul] at hlo
  simpa [ballVolume,M,mul_comm] using hlo

theorem positive_far :
    0 < FarFieldSqAvg rieszScalarKernelData negContract 0 oneR oneR_pos
      (fun _ => k4e0) (fun _ => 1) farMag 1 := by
  exact lt_of_lt_of_le
    (sq_pos_of_pos (div_pos (positiveBall farCenter) (by norm_num)))
    quantitative_far_lower

def actual_admissible_angular_witness : AdmissibleAngularBlindWitness :=
  admissibleAngularBlindWitness_of_core_obligations rieszScalarKernelData negContract
    0 oneR oneR_pos k4e0 (fun _ => 1) farMag 1 (by norm_num) (by norm_num [oneR])
    riesz_CZ rieszCancellation tail_control field_integrable positive_far

theorem strong_domination_refuted :
    ∃ (Kdata : StrainKernelData) (D : SignedDirectionContraction)
      (center : Point3) (rho : ℝ) (hrho : 0 < rho)
      (v : Point3) (mag phi : ScalarField3) (r : ℝ),
        0 < r ∧ r ≤ rho ∧
        FarFieldSqAvg Kdata D center rho hrho (fun _ => v) mag phi r >
          (directionalOscillation (fun _ => v) center r) ^ 2 :=
  admissible_angular_blind_witness_refutes_single_oscillation_domination actual_admissible_angular_witness

#print axioms quantitative_far_lower
#print axioms actual_admissible_angular_witness
#print axioms strong_domination_refuted
end G1Audit
