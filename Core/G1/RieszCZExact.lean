import G1.K4ExplicitRieszKernel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
open MeasureTheory Metric
open scoped RealInnerProductSpace
namespace G1Audit

def rieszGradient (z : Point3) : Point3 :=
  (1 / ‖z‖^4) • k4e0 - (4 * inner ℝ k4e0 z / ‖z‖^6) • z

lemma riesz_derivative (z : Point3) (hz : z ≠ 0) :
    HasFDerivAt rieszScalarKernel (innerSL ℝ (rieszGradient z)) z := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have h1 := (innerSL ℝ k4e0).hasFDerivAt (x := z)
  have hq := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.pow 2
  have hp : HasFDerivAt (fun x : Point3 => ‖x‖^4)
      ((4 * ‖z‖^2) • innerSL ℝ z) z := by
    convert hq using 1
    · funext x
      ring
    · ext w
      simp [innerSL_apply_apply, ContinuousLinearMap.smul_apply]
      ring
  have hi := (hasFDerivAt_inv (pow_ne_zero 4 hn)).comp z hp
  have hm := h1.mul hi
  convert hm using 1
  · funext x
    simp [rieszScalarKernel, div_eq_mul_inv, Function.comp_def]
  · ext w
    simp [rieszGradient, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_smul_left, inner_sub_left, ContinuousLinearMap.smul_apply]
    field_simp
    <;> ring

lemma riesz_size (z : Point3) (hz : z ≠ 0) :
    |rieszScalarKernel z| ≤ 1 / ‖z‖ ^ 3 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [rieszScalarKernel, abs_div, abs_of_nonneg (pow_nonneg hn.le _)]
  calc
    _ ≤ ‖z‖ / ‖z‖^4 := div_le_div_of_nonneg_right (rieszScalarKernel_numerator_bound z) (by positivity)
    _ = _ := by field_simp

lemma riesz_homogeneous (a : ℝ) (ha : 0 < a) (z : Point3) :
    rieszScalarKernel (a⁻¹ • z) = a^3 * rieszScalarKernel z := by
  by_cases hz : z = 0
  · subst z; simp [rieszScalarKernel]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  simp [rieszScalarKernel, inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos ha, mul_pow]
  field_simp
  <;> ring

lemma riesz_gradient_bound (z : Point3) (hz : z ≠ 0) :
    ‖rieszGradient z‖ ≤ 5 / ‖z‖^4 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold rieszGradient
  calc
    _ ≤ ‖(1 / ‖z‖^4 : ℝ) • k4e0‖ +
        ‖(4 * inner ℝ k4e0 z / ‖z‖^6 : ℝ) • z‖ := norm_sub_le _ _
    _ = 1 / ‖z‖^4 + (4 * |inner ℝ k4e0 z| / ‖z‖^6) * ‖z‖ := by
      simp [norm_smul, k4e0_norm, abs_div, abs_mul, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hn.le _), abs_of_nonneg (show (0:ℝ) ≤ 1 by norm_num),
        abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num)]
    _ ≤ 1 / ‖z‖^4 + (4*‖z‖ / ‖z‖^6)*‖z‖ := by
      gcongr
      exact rieszScalarKernel_numerator_bound z
    _ = _ := by field_simp <;> ring

lemma riesz_measurable : Measurable rieszScalarKernel := by
  unfold rieszScalarKernel
  fun_prop

def riesz_CZ : CZKernelSpec rieszScalarKernelData where
  measurable := riesz_measurable
  Csize := 1
  Cgrad := 5
  hCsize := by norm_num
  hCgrad := by norm_num
  size_bound := riesz_size
  homogeneous_degree_three a ha z := riesz_homogeneous a ha z
  gradKernel := rieszGradient
  grad_is_derivative := riesz_derivative
  gradient_decay := riesz_gradient_bound

#print axioms riesz_CZ
end G1Audit
