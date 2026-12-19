module
public import Primitive
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

/-- What remains after the one-variable normalization step, stated at
the actual requests in the proof of result(i). -/
inductive Outstanding {n : ℕ} (V : Set (Point n)) (R : Point n → Prop)
    (f : (Coord n → ℂ) → ℂ) : Prop
  | parent_curve (e : AddDim V 1) (nontrivial : ¬∀ p, R p)
      (block : Abundant V (Excluded R f))
  | specialization {k : ℕ} {A : Rows k n} (e : AddDim V 2) (hl : Low V) (hm : Maximal V A)
      (hV : Hyp (imageClosure V A)) (hF : Fold (imageClosure V A))
      (hC : AddDim (imageClosure V A) 1)
      (lo : AtLeast V (joint A) (k+1)) (hi : ¬ AtLeast V (joint A) (k+2))
      (block : Abundant (imageClosure V A) (fun p => ¬Modeled (above V A p)) ∨
        (¬∀ p, R p) ∧ ∃ u, graph u ∈ imageClosure V A ∧
          Abundant (above V A (graph u)) (Excluded R f))
  | scaling (e : AddDim V 2) (st : Strict V) (hr : SelectorRanks V)
      (block : ∀ W : Window V R, ∀ᶠ j in atTop, ∀ᶠ p in 𝓝[V] (W.v j), ¬ GoodRegular V p)

/-- Necessary alternatives under failure of the original unrestricted target.
The first is the precise normalization obstruction, with no geometry of
the exponential graph in its statement. -/
theorem resultI_obstruction (h : ¬Target) :
    ¬PlaneModel ∨ ∃ n, 0 < n ∧ ∃ V : Set (Point n), Hyp V ∧ Fold V ∧
      ∃ R, Request V R ∧ ¬Served V R ∧ ∃ f, Principal V R f ∧ Outstanding V R f := by
  by_cases hp : PlaneModel
  · right
    have hu : Uniformize := uniformize_of_plane hp
    obtain ⟨n,hn,V,hv,hf,R,req,hno,f,hpr,hr⟩ := counterexample h
    refine ⟨n,hn,V,hv,hf,R,req,hno,f,hpr,?_⟩
    cases hr with
    | curve e block root =>
      have hh := fun hm => no_uniformization hv hf e hm hu
      exact .parent_curve e (fun hr => hh (root hr)) (block.resolve_left hh)
    | @relative k A e low hm hw hd hc lo hi block root =>
      have hb : Modeled (imageClosure V A) := by_contra fun he =>
        no_uniformization hw hd hc he hu
      refine .specialization e low hm hw hd hc lo hi ?_
      by_cases rr : ∀ p, R p
      · exact Or.inl (root rr hb)
      · exact ((show _ ∨ _ from block).resolve_left (not_not.mpr hb)).imp id (fun h => ⟨rr,h⟩)
    | strict e hs hr block => exact .scaling e hs hr block
  · exact Or.inl hp
end EAC.ResultI
end
