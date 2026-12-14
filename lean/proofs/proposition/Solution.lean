-- trureturing-ref: 151c0ee11f92f0a002d8dd280aaff9240d1232ab
import Target
import D5.S3.Combinatorics.Graph.CayleyColoring.NormalLimit

open Filter MeasureTheory ProbabilityTheory
open scoped CayleyTreeProbability Topology

universe u

-- Each uniform measure uses its own discrete measurable-space instance.
private theorem moveCount_identDistrib {n k : ℕ} [NeZero k] {K : Type u}
    (embed : ZMod k ↪ K) :
    @IdentDistrib (ColoredCayleyTree.Sample n k) (CayleyTreeProbability.SourceSample n k)
      ℝ _ _ inferInstance (ColoredCayleyTree.moveCount embed)
      (fun s => (CayleyExactAudit.sourceCount embed s : ℝ))
      (ColoredCayleyTree.sourceMeasure n k) (CayleyTreeProbability.sourceMeasure n k) := by
  classical
  have sameCount :
      (fun s : CayleyTreeProbability.SourceSample n k => (CayleyExactAudit.sourceCount embed s : ℝ)) =
        ColoredCayleyTree.moveCount embed := by
    funext s
    simp only [CayleyExactAudit.sourceCount, CayleyScheduler.ranked_moves_complement,
      Fintype.card_fin] <;> rfl
  rw [sameCount]
  refine ⟨(measurable_of_countable _).aemeasurable, (measurable_of_countable _).aemeasurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (μ := ColoredCayleyTree.sourceMeasure n k) (measurable_of_countable _) hs,
    Measure.map_apply (μ := CayleyTreeProbability.sourceMeasure n k) (measurable_of_countable _) hs]
  simp only [ColoredCayleyTree.sourceMeasure, CayleyTreeProbability.sourceMeasure,
    CayleyTreeProbability.uniform, Measure.uniformOfFinset_apply]

theorem wishpool_solution : wishpool_target_prop.{u} := by
  unfold wishpool_target_prop
  intro k hk Palette embed policy
  letI : NeZero k := ⟨by omega⟩
  have clt := CayleyTreeProbability.colored_cayley_tree_clt k hk Palette embed policy
  have countLaw (N : ℕ) := moveCount_identDistrib (n := N + 1) (embed N)
  refine ⟨?_, ?_⟩
  · filter_upwards [clt.1] with N hN
    rwa [(countLaw N).variance_eq]
  · intro f
    have limit := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp clt.2) f
    refine limit.congr (fun N => ?_)
    change (∫ x, f x ∂(CayleyTreeProbability.sourceMeasure (N + 1) k).map
        (CayleyTreeProbability.sourceStandardized (embed N))) =
      ∫ s, f (ColoredCayleyTree.standardized (embed N) s)
        ∂ColoredCayleyTree.sourceMeasure (N + 1) k
    rw [integral_map (μ := CayleyTreeProbability.sourceMeasure (N + 1) k)
      (φ := CayleyTreeProbability.sourceStandardized (embed N))
      (measurable_of_countable _).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    simp only [CayleyTreeProbability.sourceStandardized, ColoredCayleyTree.standardized,
      ← (countLaw N).integral_eq, ← (countLaw N).variance_eq]
    let mean := ∫ s, ColoredCayleyTree.moveCount (embed N) s
      ∂ColoredCayleyTree.sourceMeasure (N + 1) k
    let scale := Real.sqrt (variance (ColoredCayleyTree.moveCount (embed N))
      (ColoredCayleyTree.sourceMeasure (N + 1) k))
    have normalizeMeasurable : Measurable (fun x : ℝ => (x - mean) / scale) := by
      fun_prop
    have testMeasurable : Measurable (fun x : ℝ => f ((x - mean) / scale)) :=
      f.continuous.measurable.comp normalizeMeasurable
    exact ((countLaw N).comp testMeasurable).integral_eq.symm
