-- trureturing-ref: 151c0ee11f92f0a002d8dd280aaff9240d1232ab
import Target
import D5.S3.Combinatorics.Graph.CayleyColoring.NormalLimit

open Filter MeasureTheory ProbabilityTheory
open scoped CayleyTreeProbability ENNReal Topology

universe u

-- The frozen instance applies to the whole sample. The upstream instance is assembled
-- from the permutation and coloring factors by the product instance.
private abbrev upstreamSampleMeasurableSpace (n k : ℕ) :
    MeasurableSpace (CayleyTreeProbability.SourceSample n k) :=
  @Prod.instMeasurableSpace (Equiv.Perm (Fin n)) (CayleyReduction.Colored (Fin n) (ZMod k))
    (CayleyTreeProbability.permutationMeasurableSpace n) inferInstance

private theorem upstreamSampleMeasurableSingleton (n k : ℕ) :
    @MeasurableSingletonClass (CayleyTreeProbability.SourceSample n k)
      (upstreamSampleMeasurableSpace n k) :=
  Prod.instMeasurableSingletonClass

-- The explicit deciders are inferred from the two existing filters.
private theorem filter_univ_eq_of_iff {α : Type*} [Fintype α]
    {p q : α → Prop} (decP : DecidablePred p) (decQ : DecidablePred q)
    (h : ∀ v, p v ↔ q v) :
    @Finset.filter α p decP Finset.univ = @Finset.filter α q decQ Finset.univ := by
  letI : DecidablePred p := decP
  letI : DecidablePred q := decQ
  apply Finset.ext
  intro v
  simpa only [Finset.mem_filter_univ] using h v

-- Both counts subtract the cardinality of the same set of local maxima.
private theorem sourceCount_eq_moveCount {n k : ℕ} {K : Type u}
    (embed : ZMod k ↪ K) (s : CayleyTreeProbability.SourceSample n k) :
    (CayleyExactAudit.sourceCount embed s : ℝ) = ColoredCayleyTree.moveCount embed s := by
  classical
  rw [CayleyExactAudit.sourceCount, CayleyScheduler.ranked_moves_complement, Fintype.card_fin]
  unfold CayleyProbe.filterCard ColoredCayleyTree.moveCount
  apply congrArg (fun peaks : Finset (Fin n) => ((n - peaks.card : ℕ) : ℝ))
  refine filter_univ_eq_of_iff _ _ ?_
  intro v
  simp only [CayleyScheduler.conflict, Function.comp_apply]

-- The mass assigned to a measurable set by the pushforward depends only on the
-- size of its preimage and the size of the sample.
private theorem uniform_map_apply {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (X : S → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (CayleyTreeProbability.uniform S).map X s = (Nat.card ↥(X ⁻¹' s) : ℝ≥0∞) / Nat.card S := by
  classical
  rw [Measure.map_apply (measurable_of_finite X) hs]
  let := Fintype.ofFinite S
  change Measure.uniformOfFinset (Finset.univ : Finset S) (X ⁻¹' s) = _
  rw [Measure.uniformOfFinset_apply, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  congr 2
  exact (Fintype.card_subtype (fun x => x ∈ X ⁻¹' s)).symm

private theorem moveCount_identDistrib {n k : ℕ} [NeZero k] {K : Type u}
    (embed : ZMod k ↪ K) :
    @IdentDistrib (ColoredCayleyTree.Sample n k) (CayleyTreeProbability.SourceSample n k)
      ℝ (ColoredCayleyTree.sampleMeasurableSpace n k) (upstreamSampleMeasurableSpace n k)
      inferInstance (ColoredCayleyTree.moveCount embed)
      (fun s => (CayleyExactAudit.sourceCount embed s : ℝ))
      (ColoredCayleyTree.sourceMeasure n k) (CayleyTreeProbability.sourceMeasure n k) := by
  have sameCount :
      (fun s : CayleyTreeProbability.SourceSample n k => (CayleyExactAudit.sourceCount embed s : ℝ)) =
      ColoredCayleyTree.moveCount embed :=
    funext (sourceCount_eq_moveCount embed)
  -- Fix the two measurable-space arguments before filling the distribution fields.
  refine @IdentDistrib.mk (ColoredCayleyTree.Sample n k) (CayleyTreeProbability.SourceSample n k)
    ℝ (ColoredCayleyTree.sampleMeasurableSpace n k) (upstreamSampleMeasurableSpace n k)
    inferInstance (ColoredCayleyTree.moveCount embed)
    (fun s => (CayleyExactAudit.sourceCount embed s : ℝ))
    (ColoredCayleyTree.sourceMeasure n k) (CayleyTreeProbability.sourceMeasure n k) ?_ ?_ ?_
  · letI := ColoredCayleyTree.sampleMeasurableSpace n k
    letI := ColoredCayleyTree.sampleMeasurableSingleton n k
    exact (measurable_of_finite (ColoredCayleyTree.moveCount embed)).aemeasurable
  · letI := upstreamSampleMeasurableSpace n k
    letI := upstreamSampleMeasurableSingleton n k
    exact (measurable_of_finite (fun s : CayleyTreeProbability.SourceSample n k =>
      (CayleyExactAudit.sourceCount embed s : ℝ))).aemeasurable
  · apply Measure.ext
    intro s hs
    rewrite [sameCount]
    have frozenApply := @uniform_map_apply (ColoredCayleyTree.Sample n k) inferInstance
      (ColoredCayleyTree.sampleMeasurableSpace n k) (ColoredCayleyTree.sampleMeasurableSingleton n k)
      (ColoredCayleyTree.moveCount embed) s hs
    have upstreamApply := @uniform_map_apply (CayleyTreeProbability.SourceSample n k) inferInstance
      (upstreamSampleMeasurableSpace n k) (upstreamSampleMeasurableSingleton n k)
      (ColoredCayleyTree.moveCount embed) s hs
    simpa only [ColoredCayleyTree.sourceMeasure, CayleyTreeProbability.sourceMeasure,
      CayleyTreeProbability.uniform] using frozenApply.trans upstreamApply.symm

private theorem standardized_integral_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {X : α → ℝ} {Y : β → ℝ}
    (h : IdentDistrib X Y μ ν) (f : BoundedContinuousFunction ℝ ℝ) :
    (∫ s, f ((Y s - ∫ t, Y t ∂ν) / Real.sqrt (variance Y ν)) ∂ν) =
      ∫ s, f ((X s - ∫ t, X t ∂μ) / Real.sqrt (variance X μ)) ∂μ := by
  rw [← h.integral_eq, ← h.variance_eq]
  let mean := ∫ t, X t ∂μ
  let scale := Real.sqrt (variance X μ)
  have normalizeMeasurable : Measurable (fun x : ℝ => (x - mean) / scale) := by
    fun_prop
  exact (h.comp (f.continuous.measurable.comp normalizeMeasurable)).integral_eq.symm

theorem wishpool_solution : wishpool_target_prop.{u} := by
  unfold wishpool_target_prop
  intro k hk Palette embed policy
  let : NeZero k := ⟨by omega⟩
  have clt := CayleyTreeProbability.colored_cayley_tree_clt k hk Palette embed policy
  have countLaw (N : ℕ) := moveCount_identDistrib (n := N + 1) (embed N)
  refine ⟨?_, ?_⟩
  · filter_upwards [clt.1] with N hN
    have varianceEq := @IdentDistrib.variance_eq _ _
      (ColoredCayleyTree.sampleMeasurableSpace (N + 1) k) (upstreamSampleMeasurableSpace (N + 1) k)
      _ _ _ _ (countLaw N)
    rwa [varianceEq]
  · intro f
    have limit := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp clt.2) f
    refine limit.congr (fun N => ?_)
    have mapIntegral :=
      letI := upstreamSampleMeasurableSpace (N + 1) k
      letI := upstreamSampleMeasurableSingleton (N + 1) k
      integral_map (μ := CayleyTreeProbability.sourceMeasure (N + 1) k)
        (φ := CayleyTreeProbability.sourceStandardized (embed N)) (f := (f : ℝ → ℝ))
        (measurable_of_finite (CayleyTreeProbability.sourceStandardized (embed N))).aemeasurable
        f.continuous.measurable.aestronglyMeasurable
    refine mapIntegral.trans ?_
    simpa only [CayleyTreeProbability.sourceStandardized, ColoredCayleyTree.standardized] using
      (@standardized_integral_eq _ _
        (ColoredCayleyTree.sampleMeasurableSpace (N + 1) k) (upstreamSampleMeasurableSpace (N + 1) k)
        _ _ _ _ (countLaw N) f)
