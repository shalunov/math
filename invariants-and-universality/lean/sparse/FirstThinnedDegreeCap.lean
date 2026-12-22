module

public import SharedPrefixDegreeCap

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root

noncomputable section
variable {N V I : Type u} {κ θ : Cardinal.{u}}

namespace LabeledNameGraph

variable (D : LabeledNameGraph N κ θ)

/-- The book's per-entry count implies the only independent retained-size
hypothesis needed by the unlisted-degree case. -/
theorem retained_prefix_of_per_entry (keep : Set D.RawCopies)
    (i : N → I) (b : I → Cardinal.{u})
    (he : ∀ x, D.entry x = b (i x)) (hθ : ℵ₀ ≤ θ) (hI : Cardinal.mk I ≤ θ)
    (hEntry : ∀ j, Cardinal.mk {z : keep // i z.val.1 = j} ≤ b j)
    {r : Cardinal.{u}} (hr : θ ≤ r) :
    Cardinal.mk {z : keep // D.entry z.val.1 ≤ r} ≤ r := by
  let J := {j : I // b j ≤ r}
  let f (z : {z : keep // D.entry z.val.1 ≤ r}) : Σ j : J, {y : keep // i y.val.1 = j.val} :=
    ⟨⟨i z.val.val.1, (he z.val.val.1).symm ▸ z.property⟩,⟨z.val,rfl⟩⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun a : Σ j : J, {y : keep // i y.val.1 = j.val} => a.2.val) h)
  apply (Cardinal.mk_le_of_injective hf).trans
  rw [Cardinal.mk_sigma]
  exact ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul'
    ((Cardinal.mk_subtype_le _).trans (hI.trans hr))
    (ciSup_le' fun j : J => (hEntry j.val).trans j.property))).trans_eq
      (Cardinal.mul_eq_self (hθ.trans hr))

theorem cappedCopy_strict {keep : Set D.RawCopies}
    (hKeep : ∀ r, θ ≤ r → r < κ → Cardinal.mk {z : keep // D.entry z.val.1 ≤ r} ≤ r)
    (x : D.CappedCopies keep) : valency (D.cappedCopyGraph keep) x < κ :=
  (D.cappedCopy_actual_valency_bound keep hKeep x).trans_lt (D.label_lt_cap x.val.1)

/-- The capped graph has at most κ vertices if the retained family
has the per-prefix size bound through κ. No count of all raw profiles
is inferred. -/
theorem mk_cappedCopy_le {keep : Set D.RawCopies} (hkeep : Cardinal.mk keep ≤ κ) :
    Cardinal.mk (D.CappedCopies keep) ≤ κ := by
  let f (x : D.CappedCopies keep) : keep := ⟨x.val,x.property.1⟩
  exact (Cardinal.mk_le_of_injective (f := f)
    (fun _ _ h => Subtype.ext (congrArg (fun z : keep => z.val) h))).trans hkeep

theorem valency_le_of_inducedEmbedding {W V : Type u}
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (x : V) :
    valency G x ≤ valency H (f x) := by
  let g (y : G.neighborSet x) : H.neighborSet (f x) := ⟨f y.val,f.map_adj_iff.mpr y.property⟩
  exact Cardinal.mk_le_of_injective (f := g) (fun _ _ h =>
    Subtype.ext (f.injective (congrArg (fun z : H.neighborSet (f x) => z.val) h)))

variable {G : SimpleGraph V}

/-- What the component construction needs to supply: true edges meet the
local bag rules, the bottom test accepts the assignment, and the copies
are retained. The degree inequality is not part of this input. -/
structure GuestProfiles (keep : Set D.RawCopies) (e : G ↪g D.graph) where
  profile : ∀ x, D.Profile (e x)
  kept : ∀ x, (⟨e x,profile x⟩ : D.RawCopies) ∈ keep
  bottom : ∀ x, D.BottomValid ⟨e x,profile x⟩
  order : ∀ {x y}, G.Adj x y → D.CrossCap ⟨e x,profile x⟩ ⟨e y,profile y⟩
  common : ∀ {x y}, G.Adj x y → D.CommonBags ⟨e x,profile x⟩ ⟨e y,profile y⟩
  own : ∀ {x y}, G.Adj x y → D.OwnBagWitness ⟨e x,profile x⟩ ⟨e y,profile y⟩

def GuestProfiles.embed {keep : Set D.RawCopies} {e : G ↪g D.graph}
    (F : D.GuestProfiles keep e) : G ↪g D.cappedCopyGraph keep where
  toFun x := ⟨⟨e x,F.profile x⟩,F.kept x,F.bottom x⟩
  inj' := fun _ _ h => e.injective (congrArg (fun z : D.CappedCopies keep => z.val.1) h)
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      have ha : D.copyGraph.Adj ⟨e x,F.profile x⟩ ⟨e y,F.profile y⟩ := h
      exact e.map_adj_iff.mp ha.1
    · intro h
      exact ⟨e.map_adj_iff.mpr h,F.order h,F.common h,F.own h,F.own (G.symm.symm _ _ h)⟩

/-- Exact ambient valency preservation once a compatible instance of the
actual shared profiles is supplied. Only the ambient upper inequality
needs the cap proof; inducedness gives the opposite inequality. -/
theorem GuestProfiles.embed_preserves_valency {keep : Set D.RawCopies} {e : G ↪g D.graph}
    (F : D.GuestProfiles keep e)
    (hKeep : ∀ r, θ ≤ r → r < κ → Cardinal.mk {z : keep // D.entry z.val.1 ≤ r} ≤ r)
    (hLabel : ∀ x, D.label (e x) = valency G x) :
    PreservesValency G (D.cappedCopyGraph keep) (F.embed D) := by
  intro x
  apply le_antisymm (valency_le_of_inducedEmbedding (F.embed D) x)
  exact (D.cappedCopy_actual_valency_bound keep hKeep (F.embed D x)).trans_eq (hLabel x)

end LabeledNameGraph

variable {k : Cardinal.{u}} (P : AddressPools (entryScale (κ := κ) (k := k)))
variable (U : ∀ i : SuccessorEntry κ k, SimpleGraph (entryScale i).ord.ToType)
variable (A : NameMenu P κ)

/-- Specialize the degree-cap construction to the actual output of first
thinning. It uses exactly the same inherited entry and degree labels. -/
def firstThinnedLabels (hθk : θ < k) (hk : k < κ) :
    LabeledNameGraph (selectedNames P A) κ θ where
  graph := selectedNameGraph P U A
  entry x := entryScale x.val.1
  label x := x.val.2.label.value
  theta_lt_entry x := hθk.trans_le x.val.1.property.1
  entry_lt_cap x := x.val.1.val.value_lt
  label_lt_cap x := x.val.2.label.value_lt
  theta_lt_cap := hθk.trans hk

/-- In the actual name graph the inherited cross-entry guard is already
present, so the profile lift does not have to reimpose it on the guest. -/
theorem firstThinned_crossCap (hθk : θ < k) (hk : k < κ)
    {x y : (firstThinnedLabels P U A hθk hk).RawCopies}
    (h : (firstThinnedLabels P U A hθk hk).graph.Adj x.1 y.1) :
    (firstThinnedLabels P U A hθk hk).CrossCap x y := by
  have hj : (nameGraph P U κ).Adj x.1.val y.1.val := h
  constructor
  · intro hlt
    rcases hj with ⟨he,_⟩ | ⟨_,hd,_⟩ | ⟨h',_,_⟩
    · exact False.elim (hlt.ne (congrArg entryScale he))
    · exact hd
    · exact False.elim (hlt.not_ge h'.le)
  · intro hlt
    rcases hj with ⟨he,_⟩ | ⟨h',_,_⟩ | ⟨_,hd,_⟩
    · exact False.elim (hlt.ne (congrArg entryScale he.symm))
    · exact False.elim (hlt.not_ge h'.le)
    · exact hd

end

#print axioms LabeledNameGraph.retained_prefix_of_per_entry
#print axioms LabeledNameGraph.GuestProfiles.embed_preserves_valency
#print axioms firstThinned_crossCap

end IU.ValencyUpper

