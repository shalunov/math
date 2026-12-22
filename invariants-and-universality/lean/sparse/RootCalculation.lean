module

public import RootLossExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root

/-- Matching the printed notion of isometry: extended-distance-preserving
functions already preserve equality and adjacency in both directions. -/
def embeddingOfEDist {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (h : PreservesEDist G H f) : G ↪g H where
  toFun := f
  inj' := by
    intro x y hxy
    apply (SimpleGraph.edist_eq_zero_iff (G := G)).mp
    rw [← h x y,hxy,SimpleGraph.edist_self]
  map_rel_iff' := by
    intro x y
    change H.Adj (f x) (f y) ↔ G.Adj x y
    rw [← SimpleGraph.edist_eq_one_iff_adj,← SimpleGraph.edist_eq_one_iff_adj,h]

variable {I : Type u} [Nonempty I] {κ : Cardinal.{u}} {b : I → Cardinal.{u}}

noncomputable def packPositiveLength (s : Scales I κ b) (L : ℕ) :
    Tuple b → PointedCode κ :=
  match L with
  | 0 => pack s
  | 1 => pack s
  | n+2 => packUniform n s

/-- Edition VII Lemma uni:val:root: the same cofinal family of normalized
coordinates yields the rooted induced and unrooted induced conclusions,
and both isometric conclusions for every fixed positive length.
The capped and arbitrary host conventions agree at every cover budget. -/
theorem uni_val_root_calculation (κ : Cardinal.{u}) (hSing : κ.IsSingular)
    (S : Set Cardinal.{u}) (hInf : ∀ i ∈ S, ℵ₀ ≤ i) (hBelow : ∀ i ∈ S, i < κ)
    (hIndex : ∀ i ∈ S, Cardinal.mk S ≤ Cardinal.lift.{u+1} i)
    (hCof : ∀ d < κ, ∃ i ∈ S, d ≤ i) :
    ∃ (J : Type u) (e : J ≃ S) (hJ : Nonempty J),
      letI := hJ
      ∃ s : Scales J κ (fun i : J => (e i).1),
        RootedInducedResult (pack s) ∧
        UnrootedJoint false (pack s) (Order.cof (Tuple (fun i : J => (e i).1))) ∧
        ∀ L : ℕ, 0 < L →
          RootedIsoCount (packPositiveLength s L) ∧
          UnrootedJoint true (packPositiveLength s L) (Order.cof (Tuple (fun i : J => (e i).1))) := by
  obtain ⟨J,e,hJ,s,h₁,_,h₂⟩ := uni_val_root_singular_all_lengths κ hSing S hInf hBelow hIndex hCof
  let _ : Nonempty J := hJ
  let _ : Nonempty (Tuple (fun i : J => (e i).1)) := ⟨fun _ => ⟨∅,⊥⟩⟩
  refine ⟨J,e,hJ,s,uni_val_root_rooted_induced s,unrooted_root_induced s,?_⟩
  intro L hL
  have hv : RootedIsoCount (packPositiveLength s L) := by
    cases L with
    | zero => omega
    | succ L =>
      cases L with
      | zero => exact h₁
      | succ n => exact h₂ n
  exact ⟨hv,unrooted_from_isometric_joint s.lambdaInfinite _ hv⟩

#print axioms embeddingOfEDist
#print axioms uni_val_root_calculation

end IU.Root
