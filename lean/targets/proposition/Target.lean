import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

universe u

abbrev ColoredCayleyTree.Tree (n : ℕ) := {G : SimpleGraph (Fin n) // G.IsTree}

abbrev ColoredCayleyTree.Coloring (n k : ℕ) :=
  (Fin n × ColoredCayleyTree.Tree n) × (Fin n → ZMod k)

abbrev ColoredCayleyTree.Sample (n k : ℕ) :=
  Equiv.Perm (Fin n) × ColoredCayleyTree.Coloring n k

instance ColoredCayleyTree.sampleMeasurableSpace (n k : ℕ) :
    MeasurableSpace (ColoredCayleyTree.Sample n k) := ⊤

instance ColoredCayleyTree.sampleMeasurableSingleton (n k : ℕ) :
    MeasurableSingletonClass (ColoredCayleyTree.Sample n k) := ⟨fun _ => trivial⟩

noncomputable def ColoredCayleyTree.sourceMeasure (n k : ℕ) [NeZero k] :
    Measure (ColoredCayleyTree.Sample n k) :=
  letI : Fintype (ColoredCayleyTree.Sample n k) := Fintype.ofFinite _
  Measure.uniformOfFinset Finset.univ

def ColoredCayleyTree.FreePolicy {n : ℕ} {K : Type u} (G : SimpleGraph (Fin n)) :=
  (past : List (Fin n)) → (color : Fin n → K) → (v : Fin n) →
    (∃ w, G.Adj v w ∧ color v = color w) →
      {new : K // ∀ w, G.Adj v w → new ≠ color w}

/-- The number of vertices minus the number of local maxima of the rank
on the initial conflict graph, including isolated vertices among the maxima.
The ranked sequential scheduler gives this count pathwise. -/
noncomputable def ColoredCayleyTree.moveCount {n k : ℕ} {K : Type u}
    (embed : ZMod k ↪ K) (s : ColoredCayleyTree.Sample n k) : ℝ := by
  classical
  let peaks := Finset.univ.filter fun v : Fin n =>
    ∀ w, s.2.1.2.val.Adj v w ∧ embed (s.2.2 v) = embed (s.2.2 w) → s.1 w < s.1 v
  exact ((n - peaks.card : ℕ) : ℝ)

noncomputable def ColoredCayleyTree.standardized {n k : ℕ} [NeZero k] {K : Type u}
    (embed : ZMod k ↪ K) (s : ColoredCayleyTree.Sample n k) : ℝ :=
  let X : ColoredCayleyTree.Sample n k → ℝ := ColoredCayleyTree.moveCount embed
  let μ := ColoredCayleyTree.sourceMeasure n k
  (X s - ∫ t, X t ∂μ) / Real.sqrt (variance X μ)

def wishpool_target_prop : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (Palette : ℕ → Type u) (embed : ∀ N, ZMod k ↪ Palette N)
    (policy : ∀ (N : ℕ) (s : ColoredCayleyTree.Coloring (N + 1) k),
      ColoredCayleyTree.FreePolicy (K := Palette N) s.1.2.val),
    letI : NeZero k := ⟨by omega⟩
    (∀ᶠ N : ℕ in atTop,
      0 < variance (ColoredCayleyTree.moveCount (n := N + 1) (embed N))
        (ColoredCayleyTree.sourceMeasure (N + 1) k)) ∧
      ∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun N : ℕ =>
          ∫ s, f (ColoredCayleyTree.standardized (embed N) s)
            ∂ColoredCayleyTree.sourceMeasure (N + 1) k) atTop
          (𝓝 (∫ x, f x ∂gaussianReal 0 1))
