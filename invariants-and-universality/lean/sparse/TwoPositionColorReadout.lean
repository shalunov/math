module
public import ValencyDiagonalCore

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.TwoPosition.ColorReadout
noncomputable section

def markedLabel (d : Cardinal.{u}) : Cardinal.{u} := if d < ℵ₀ then d + 1 else d
def unmarkedLabel (d : Cardinal.{u}) : Cardinal.{u} := if d < ℵ₀ then (↑(d.toNat - 1) : Cardinal.{u}) else d

theorem unmarked_marked (d : Cardinal.{u}) : unmarkedLabel (markedLabel d) = d := by
  classical
  by_cases hd : d < ℵ₀
  · have hs := Cardinal.add_one_lt_of_lt le_rfl hd
    rw [markedLabel,ite_eq_left hd,unmarkedLabel,ite_eq_left hs,
      Cardinal.toNat_add hd (by simp),(show Cardinal.toNat (1 : Cardinal.{u}) = 1 from Cardinal.toNat_natCast 1),Nat.add_sub_cancel,
      Cardinal.cast_toNat_of_lt_aleph0 hd]
  · simp [markedLabel,unmarkedLabel,hd]

structure Markers (V C : Type u) where
  graph : SimpleGraph V
  label : V → Cardinal.{u}
  mark : C ↪ V
  cap : C → Cardinal.{u}
  extraExcluded : Set V
  labelBounds : ∀ v, valency graph v ≤ label v
  markerBounds : ∀ c, label (mark c) ≤ cap c

variable {V C : Type u} (M : Markers V C)

def Visible := {x : V | x ∉ (Set.range M.mark ∪ M.extraExcluded) ∧ ∃! c : C, M.graph.Adj x (M.mark c)}

def colored : SimpleGraph (Visible M) := M.graph.induce (Visible M)

def color (x : Visible M) : C := x.property.2.exists.choose

theorem sees_color (x : Visible M) : M.graph.Adj x.val (M.mark (color M x)) :=
  x.property.2.exists.choose_spec

theorem color_of_sees (x : Visible M) (c : C) (h : M.graph.Adj x.val (M.mark c)) :
    color M x = c := by
  obtain ⟨k,_,hk⟩ := x.property.2
  exact (hk _ (sees_color M x)).trans (hk _ h).symm

def restored (x : Visible M) : Cardinal.{u} := unmarkedLabel (M.label x.val)

theorem actual_color_size (c : C) : Cardinal.mk {x : Visible M // color M x = c} ≤ M.cap c := by
  let f (x : {x : Visible M // color M x = c}) : M.graph.neighborSet (M.mark c) :=
    ⟨x.val.val,(x.property ▸ sees_color M x.val).symm⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : M.graph.neighborSet (M.mark c) => z.val) h))
  exact (Cardinal.mk_le_of_injective hf).trans ((M.labelBounds _).trans (M.markerBounds c))

def withRemoved (x : Visible M) :
    Option ((colored M).neighborSet x) ↪ M.graph.neighborSet x.val where
  toFun
    | none => ⟨M.mark (color M x),sees_color M x⟩
    | some y => ⟨y.val.val,y.property⟩
  inj' := by
    rintro (_|y) (_|z) h
    · rfl
    · exact (z.val.property.1 (Or.inl ⟨color M x,congrArg Subtype.val h⟩)).elim
    · exact (y.val.property.1 (Or.inl ⟨color M x,(congrArg Subtype.val h).symm⟩)).elim
    · exact congrArg some (Subtype.ext (Subtype.ext (congrArg (fun a : M.graph.neighborSet x.val => a.val) h)))

theorem restored_bounds_actual (x : Visible M) :
    valency (colored M) x ≤ restored M x := by
  classical
  have h :=
    (Cardinal.mk_le_of_injective (withRemoved M x).injective).trans (M.labelBounds x.val)
  rw [Cardinal.mk_option] at h
  change valency (colored M) x + 1 ≤ M.label x.val at h
  have h₀ : valency (colored M) x ≤ M.label x.val := (le_add_of_nonneg_right zero_le).trans h
  by_cases hFinite : M.label x.val < ℵ₀
  · have hFin : valency (colored M) x < ℵ₀ := h₀.trans_lt hFinite
    have hn := Cardinal.toNat_le_toNat h hFinite
    rw [Cardinal.toNat_add hFin (by simp),(show Cardinal.toNat (1 : Cardinal.{u}) = 1 from Cardinal.toNat_natCast 1)] at hn
    unfold restored unmarkedLabel
    rw [ite_eq_left hFinite,← Cardinal.cast_toNat_of_lt_aleph0 hFin]
    exact_mod_cast (show (valency (colored M) x).toNat ≤ (M.label x.val).toNat-1 by omega)
  · simpa only [restored,unmarkedLabel,ite_eq_right hFinite] using h₀

theorem restored_le_before (x : Visible M) : restored M x ≤ M.label x.val := by
  classical
  unfold restored unmarkedLabel
  split
  · rename_i h
    conv_rhs => rw [← Cardinal.cast_toNat_of_lt_aleph0 h]
    exact_mod_cast Nat.sub_le _ _
  · exact le_rfl

section Placement

variable {X : Type u} {G : SimpleGraph X} (f : G ↪g M.graph)
  (c : X → C) (d : X → Cardinal.{u})
  (hne : ∀ x, f x ∉ (Set.range M.mark ∪ M.extraExcluded))
  (hAdj : ∀ x b, M.graph.Adj (f x) (M.mark b) ↔ b = c x)
  (hLabel : ∀ x, M.label (f x) = markedLabel (d x))

def coloredIn : G ↪g colored M where
  toFun x := ⟨f x,hne x,⟨c x,(hAdj x _).mpr rfl,fun b hb => (hAdj x b).mp hb⟩⟩
  inj' := fun _ _ h => f.injective (congrArg Subtype.val h)
  map_rel_iff' := f.map_adj_iff

theorem recovered_color (x : X) : color M (coloredIn M f c hne hAdj x) = c x :=
  color_of_sees M _ _ ((hAdj x _).mpr rfl)

include hLabel in
theorem recovered_label (x : X) : restored M (coloredIn M f c hne hAdj x) = d x :=
  (congrArg unmarkedLabel (hLabel x)).trans (unmarked_marked (d x))

end Placement

#print axioms actual_color_size
#print axioms restored_bounds_actual
#print axioms recovered_color
#print axioms recovered_label

section CountPlacements
variable {W Γ : Type u}

def LocatedMarkers (H : SimpleGraph W) (label : W → Cardinal.{u}) (χ : Cardinal.{u})
    (cap : Γ → Cardinal.{u}) :=
  Σ a : {x : W // label x = χ},
    {f : Γ ↪ H.neighborSet a.val // ∀ b, label (f b).val ≤ cap b}

theorem pow_self_eq_two_pow {χ : Cardinal.{u}} (hχ : ℵ₀ ≤ χ) : χ ^ χ = 2 ^ χ := by
  apply le_antisymm
  · exact (Cardinal.power_le_power_right (Cardinal.cantor χ).le).trans_eq
      (by rw [← Cardinal.power_mul,Cardinal.mul_eq_self hχ])
  · exact Cardinal.power_le_power_right ((by simp : (2 : Cardinal.{u}) ≤ ℵ₀).trans hχ)

theorem placements_at_most_t (H : SimpleGraph W) (label : W → Cardinal.{u})
    (χ t : Cardinal.{u}) (cap : Γ → Cardinal.{u}) (hχ : ℵ₀ ≤ χ)
    (ht : (2 : Cardinal.{u}) ^ χ ≤ t) (hW : Cardinal.mk W ≤ t) (hΓ : Cardinal.mk Γ ≤ χ)
    (hLabel : ∀ w, valency H w ≤ label w) :
    Cardinal.mk (LocatedMarkers H label χ cap) ≤ t := by
  have ht0 := (hχ.trans (Cardinal.cantor χ).le).trans ht
  have hC (a : {x : W // label x = χ}) : Cardinal.mk (H.neighborSet a.val) ≤ χ :=
    (hLabel a.val).trans_eq a.property
  have he (a : {x : W // label x = χ}) :
      Cardinal.mk {f : Γ ↪ H.neighborSet a.val // ∀ b, label (f b).val ≤ cap b} ≤ t := by
    apply (Cardinal.mk_subtype_le _).trans
    apply (Cardinal.mk_le_of_injective Function.Embedding.coe_injective).trans
    rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id]
    exact (((Cardinal.power_le_power_right (hC a)).trans
      (Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hχ).ne' hΓ)).trans_eq
      (pow_self_eq_two_pow hχ)).trans ht
  unfold LocatedMarkers
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_sum _ _ he).trans (by
    rw [Cardinal.sum_const']
    exact (mul_le_mul' ((Cardinal.mk_subtype_le _).trans hW) le_rfl).trans_eq (Cardinal.mul_eq_self ht0))

def atPlacement (H : SimpleGraph W) (label : W → Cardinal.{u}) {χ : Cardinal.{u}}
    (cap : Γ → Cardinal.{u}) (hLabel : ∀ w, valency H w ≤ label w)
    (p : LocatedMarkers H label χ cap) : Markers W Γ :=
  ⟨H,label,p.2.val.trans ⟨Subtype.val,Subtype.val_injective⟩,cap,{p.1.val},hLabel,p.2.property⟩

theorem candidate_size (H : SimpleGraph W) (label : W → Cardinal.{u}) {χ t : Cardinal.{u}}
    (cap : Γ → Cardinal.{u}) (hLabel : ∀ w, valency H w ≤ label w)
    (hW : Cardinal.mk W ≤ t) (p : LocatedMarkers H label χ cap) :
    Cardinal.mk (Visible (atPlacement H label cap hLabel p)) ≤ t :=
  (Cardinal.mk_subtype_le _).trans hW

end CountPlacements

#print axioms placements_at_most_t
#print axioms candidate_size

end
end IU.Root.TwoPosition.ColorReadout
