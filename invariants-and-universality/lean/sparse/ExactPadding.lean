module
public import ValencyDiagonalCore

@[expose] public section
open scoped Cardinal
universe u

namespace IU.Root.TwoPosition.ExactPadding
noncomputable section

variable {V : Type u} (G : SimpleGraph V) (d : V → Cardinal.{u})

def leafCount (x : V) : Cardinal.{u} :=
  if d x < ℵ₀ then (↑((d x).toNat - (valency G x).toNat) : Cardinal.{u}) else d x

theorem leafCount_le (x : V) : leafCount G d x ≤ d x := by
  classical
  unfold leafCount
  split
  · rename_i h
    conv_rhs => rw [← Cardinal.cast_toNat_of_lt_aleph0 h]
    exact_mod_cast Nat.sub_le _ _
  · exact le_rfl

theorem sum_exact (x : V) (h : valency G x ≤ d x) :
    valency G x + leafCount G d x = d x := by
  classical
  unfold leafCount
  split
  · rename_i hF
    have hvF := h.trans_lt hF
    have hnat := Cardinal.toNat_le_toNat h hF
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hvF,← Cardinal.cast_toNat_of_lt_aleph0 hF]
    norm_cast
    omega
  · rename_i hI
    rw [add_comm]
    exact Cardinal.add_eq_left (le_of_not_gt hI) h

abbrev Leaves (x : V) := (leafCount G d x).ord.ToType
abbrev PadVertex := V ⊕ (Σ x : V,Leaves G d x)

def padAdj : PadVertex G d → PadVertex G d → Prop
  | .inl x,.inl y => G.Adj x y
  | .inl x,.inr y | .inr y,.inl x => x = y.1
  | .inr _, .inr _ => False

def padded : SimpleGraph (PadVertex G d) where
  Adj := padAdj G d
  symm.symm := by
    rintro (x|x) (y|y) h
    · exact (show G.Adj x y from h).symm
    · exact h
    · exact h
    · exact h
  loopless.irrefl := by
    rintro (x|x) h
    · exact (show G.Adj x x from h).ne rfl
    · exact h

def oldIn : G ↪g padded G d where
  toEmbedding := ⟨Sum.inl,Sum.inl_injective⟩
  map_rel_iff' := Iff.rfl

def neighborIso (x : V) : G.neighborSet x ⊕ Leaves G d x ≃ (padded G d).neighborSet (oldIn G d x) := by
  let f : G.neighborSet x ⊕ Leaves G d x → (padded G d).neighborSet (oldIn G d x)
    | .inl y => ⟨.inl y.val,y.property⟩
    | .inr y => ⟨.inr ⟨x,y⟩,rfl⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (y|y) (z|z) h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
    · exact (Sum.inl_ne_inr (congrArg Subtype.val h)).elim
    · exact (Sum.inr_ne_inl (congrArg Subtype.val h)).elim
    · have he : (Sigma.mk x y : Σ x : V,Leaves G d x) = Sigma.mk x z := Sum.inr.inj (congrArg Subtype.val h)
      exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  · rintro ⟨(y|⟨z,k⟩),hz⟩
    · exact ⟨.inl ⟨y,hz⟩,rfl⟩
    · change x = z at hz
      subst z
      exact ⟨.inr k,rfl⟩

theorem padded_old_valency (x : V) (h : valency G x ≤ d x) :
    valency (padded G d) (oldIn G d x) = d x := by
  rw [valency,← Cardinal.mk_congr (neighborIso G d x)]
  simp only [Cardinal.mk_sum,Cardinal.lift_id,Leaves,Cardinal.mk_ord_toType]
  exact sum_exact G d x h

theorem padded_leaf_valency (x : V) (p : Leaves G d x) :
    valency (padded G d) (.inr ⟨x,p⟩) = 1 := by
  have h : (padded G d).neighborSet (.inr ⟨x,p⟩) = {Sum.inl x} := by
    ext q
    rcases q with (y|z)
    · change y = x ↔ Sum.inl y = Sum.inl x
      exact ⟨congrArg Sum.inl,Sum.inl.inj⟩
    · exact ⟨False.elim,fun hh => (Sum.inr_ne_inl hh).elim⟩
  rw [valency,h,Cardinal.mk_singleton]

theorem padded_size {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hV : Cardinal.mk V ≤ b)
    (hD : ∀ x, d x ≤ b) : Cardinal.mk (PadVertex G d) ≤ b := by
  have hL (x : V) : Cardinal.mk (Leaves G d x) ≤ b :=
    (Cardinal.mk_ord_toType _).trans_le ((leafCount_le G d x).trans (hD x))
  have hS : Cardinal.mk (Σ x : V,Leaves G d x) ≤ b := by
    rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_sum _ _ hL).trans
      (by rw [Cardinal.sum_const']; exact (mul_le_mul' hV le_rfl).trans_eq (Cardinal.mul_eq_self hb))
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact Cardinal.add_le_of_le hb hV hS

/-- Exact padding never changes old adjacency. Every requested degree is
filled by private leaves, including exact finite degrees. -/
theorem pad_to_degrees {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hV : Cardinal.mk V ≤ b)
    (hD : ∀ x, d x ≤ b) (h : ∀ x, valency G x ≤ d x) :
    ∃ H : GraphCode b, ∃ e : G ↪g H.graph, ∀ x, valency H.graph (e x) = d x := by
  let H := GraphCode.ofGraph (padded G d) (padded_size G d hb hV hD)
  let iso := GraphCode.normalIso (padded G d) (padded_size G d hb hV hD)
  exact ⟨H,iso.toEmbedding.comp (oldIn G d),fun x =>
    (valency_iso iso (oldIn G d x)).symm.trans (padded_old_valency G d x (h x))⟩

#print axioms padded_old_valency
#print axioms padded_leaf_valency
#print axioms pad_to_degrees

end
end IU.Root.TwoPosition.ExactPadding
