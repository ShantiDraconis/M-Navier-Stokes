import G1.RieszCZExact
import Mathlib.MeasureTheory.Measure.Haar.Unique
noncomputable section
open MeasureTheory Metric Set
namespace G1Audit
def rieszAnnulus (a b : ℝ) : Set Point3 :=
  Metric.closedBall (0 : Point3) b \ Metric.ball 0 a

lemma riesz_annulus_integrable (a b : ℝ) (ha : 0 < a) :
    IntegrableOn rieszScalarKernel (rieszAnnulus a b) := by
  apply ContinuousOn.integrableOn_compact ((isCompact_closedBall (0 : Point3) b).diff Metric.isOpen_ball)
  intro z hz
  have hz0 : z ≠ 0 := by
    intro heq; subst z
    exact hz.2 (by simpa [Metric.mem_ball] using ha)
  exact (riesz_derivative z hz0).continuousAt.continuousWithinAt

lemma riesz_annulus_neg (a b : ℝ) (z : Point3) :
    -z ∈ rieszAnnulus a b ↔ z ∈ rieszAnnulus a b := by
  simp [rieszAnnulus, Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm]

lemma riesz_annulus_zero (a b : ℝ) :
    (∫ z in rieszAnnulus a b, rieszScalarKernel z) = 0 := by
  have hm : MeasurableSet (rieszAnnulus a b) :=
    measurableSet_closedBall.diff measurableSet_ball
  let g : Point3 → ℝ := (rieszAnnulus a b).indicator rieszScalarKernel
  have hg : (fun z => g (-z)) = fun z => -g z := by
    funext z
    by_cases hz : z ∈ rieszAnnulus a b
    · have hn := (riesz_annulus_neg a b z).2 hz
      simp [g, hz, hn, rieszScalarKernel_odd]
    · have hn : -z ∉ rieszAnnulus a b := fun h => hz ((riesz_annulus_neg a b z).1 h)
      simp [g, hz, hn]
  have h := (Measure.measurePreserving_neg (volume : Measure Point3)).integral_comp
    (Homeomorph.neg Point3).measurableEmbedding g
  change (∫ z, g (-z)) = ∫ z, g z at h
  rw [hg, integral_neg] at h
  rw [← integral_indicator hm]
  change (∫ z, g z) = 0
  linarith

theorem rieszCancellation : KernelCancellationSpec rieszScalarKernelData where
  annularIntegrable a b ha _ := riesz_annulus_integrable a b ha
  annular_mean_zero a b _ _ := riesz_annulus_zero a b

#print axioms rieszCancellation
end G1Audit
