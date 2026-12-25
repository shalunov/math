import IU1853PlanRefine

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι κ : Type} {s : ℕ → ℕ} {T : ι → κ → BinNode}
    {G : (ι → κ) → (ι → BinNode) → Prop}

theorem Rich.weaken (h : Rich s T G) {G' : (ι → κ) → (ι → BinNode) → Prop}
    (hw : ∀ w z, G w z → G' w z) : Rich s T G' := by
  intro n
  obtain ⟨m,hm,M,hM,hcov,hg⟩ := h n
  exact ⟨m,hm,M,hM,hcov,fun w z hz => hw w z (hg w z hz)⟩

/-- Decide the color of each prescribed tuple and section in turn.
Each refinement keeps earlier decisions on the full product of
the corresponding factors at arbitrarily high synchronized levels. -/
theorem Rich.stabilize_finite [Finite ι] [Nonempty ι]
    (h : Rich s T G) (ih : OneHD ι) (hs : StrictMono s) {q : ℕ}
    (ht : ∀ i u, (T i u).length = s q) (P : (ι → BinNode) → BinNode → Prop)
    {F : Set ((ι → κ) × BinNode)} (hf : F.Finite) :
    ∃ d ≥ q, ∃ T' : ι → κ → BinNode,
      (∀ i u, (T' i u).length = s d ∧ T i u <+: T' i u) ∧
      ∃ C : (ι → κ) → BinNode → Prop,
        Rich s T' (fun w z => G w z ∧ ∀ y : BinNode, (w,y) ∈ F → (P z y ↔ C w y)) := by
  classical
  induction F, hf using Set.Finite.induction_on with
  | empty =>
    refine ⟨q,le_rfl,T,fun i u => ⟨ht i u,List.prefix_rfl⟩,fun _ _ => False,?_⟩
    exact h.weaken (fun _ _ hg => ⟨hg,fun _ he => (notMem_empty _ he).elim⟩)
  | @insert p F _ _ hind =>
    obtain ⟨x,y⟩ := p
    obtain ⟨d,hd,U,hu,C,hc⟩ := hind
    let c (z : ι → BinNode) := decide (P z y)
    obtain ⟨e,he,V,hv,b,hb⟩ := hc.refine_one ih hs (fun i u => (hu i u).1) x c
    let D (w : ι → κ) (v : BinNode) := if (w,v) = (x,y) then b = true else C w v
    refine ⟨e,hd.trans he,V,fun i u => ⟨(hv i u).1,(hu i u).2.trans (hv i u).2⟩,D,?_⟩
    apply hb.weaken
    intro w z hz
    refine ⟨hz.1.1,?_⟩
    intro v hm
    unfold D
    by_cases hxy : (w,v) = (x,y)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
      rw [ite_eq_left rfl,← hz.2 rfl]
      exact decide_eq_true_iff.symm
    · rw [ite_eq_right hxy]
      exact hz.1.2 v ((mem_insert_iff.1 hm).resolve_left hxy)

/-- Apply finite stabilization to every vector of live cells and
every word of the specified height in the last coordinate. -/
theorem Rich.stabilize [Finite ι] [Nonempty ι] [Finite κ]
    (h : Rich s T G) (ih : OneHD ι) (hs : StrictMono s) {q : ℕ}
    (ht : ∀ i u, (T i u).length = s q) (H : ℕ)
    (P : (ι → BinNode) → BinNode → Prop) :
    ∃ d ≥ q, ∃ T' : ι → κ → BinNode,
      (∀ i u, (T' i u).length = s d ∧ T i u <+: T' i u) ∧
      ∃ C : (ι → κ) → BinNode → Prop,
        Rich s T' (fun w z => G w z ∧ ∀ y : BinNode, y.length = H → (P z y ↔ C w y)) := by
  obtain ⟨d,hd,U,hu,C,hc⟩ := h.stabilize_finite ih hs ht P
    ((finite_univ : (univ : Set (ι → κ)).Finite).prod (List.finite_length_eq Bool H))
  refine ⟨d,hd,U,hu,C,?_⟩
  exact hc.weaken (fun w _ hz => ⟨hz.1,fun y hy => hz.2 y ⟨mem_univ w,hy⟩⟩)

#print axioms Rich.weaken
#print axioms Rich.stabilize_finite
#print axioms Rich.stabilize

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
