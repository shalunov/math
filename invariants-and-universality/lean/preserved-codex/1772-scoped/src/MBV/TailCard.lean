import MBV.TailFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

/-- At a singular cardinal away from the aleph fixed points the printed
exponent is strictly smaller than the ambient cardinal. -/
theorem nonfixed_index {ρ : Cardinal.{u}} (hr : ρ.IsSingular) (hn : ℵ_ ρ.ord ≠ ρ) :
    ∃ α : Ordinal.{u}, ℵ_ α = ρ ∧ α.card + ℵ₀ < ρ := by
  obtain ⟨α,he⟩ := mem_range_aleph_iff.mpr hr.aleph0_le
  have ha : α < ρ.ord := aleph_lt_aleph.mp
    (he.trans_lt ((le_aleph_ord ρ).lt_of_ne hn.symm))
  have hi : ℵ₀ < ρ := hr.aleph0_le.lt_of_ne (fun e => hr.not_isRegular (e ▸ isRegular_aleph0))
  exact ⟨α,he,Cardinal.add_lt_of_lt hr.aleph0_le (Cardinal.lt_ord.mp ha) hi⟩

/-- Each entry on either tail has an aleph index strictly below α. -/
theorem tail_size {ρ k : Cardinal.{u}} {s : Bool} {α : Ordinal.{u}} (he : ℵ_ α = ρ) :
    #(CardTail ρ k s) ≤ α.card + ℵ₀ := by
  let f (i : CardTail ρ k s) : α.ToType :=
    Ordinal.ToType.mk ⟨i.val.toOrd.val,aleph_lt_aleph.mp (i.property.2.1.trans_eq he.symm)⟩
  have inj : Function.Injective f := by
    intro i j h
    have e := (Ordinal.ToType.mk (o := α)).injective h
    have val := congrArg Subtype.val e
    exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext val))
  exact (mk_le_of_injective inj).trans ((mk_toType α).trans_le (self_le_add_right _ _))

/-- The checked roster includes every infinite cardinal in the specified
interval, with the successor restriction only when the flag is set. -/
theorem tail_hit {ρ k b : Cardinal.{u}} {s : Bool} (hi : ℵ₀ ≤ b) (hk : k ≤ b) (hb : b < ρ)
    (hs : s = true → ∃ a, b = succ a) : ∃ i : CardTail ρ k s, entry i = b := by
  obtain ⟨β,he⟩ := mem_range_aleph_iff.mpr hi
  let j : DeltaCount.Stage ρ :=
    Ordinal.ToType.mk ⟨β,Cardinal.lt_ord.mpr (β.card_le_aleph.trans_lt (he.trans_lt hb))⟩
  have hj : ℵ_ j.toOrd.val = b := by
    simpa only [j,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] using he
  exact ⟨⟨j,hk.trans_eq hj.symm,hj.trans_lt hb,fun e => hj.symm ▸ hs e⟩,hj⟩

/-- The limit step in small covers. Enumerate all infinite cardinal cuts
below a with at most the printed exponent many slots. Pull back their
initial segments along an enumeration of X. -/
theorem split_limit {ρ r a : Cardinal.{u}} {α : Ordinal.{u}}
    (he : ℵ_ α = ρ) (hi : α.card + ℵ₀ ≤ r) (h : r < a) (ht : a < ρ)
    (lim : ∀ k, a ≠ succ k) (X : Type u) (hx : #X = a) :
    ∃ S : DeltaCount.Stage (α.card + ℵ₀) → Set X, (∀ i, #(S i) < a) ∧
      ∀ x, ∃ i, x ∈ S i := by
  classical
  have ha : ℵ₀ < a := (self_le_add_left _ _).trans_lt (hi.trans_lt h)
  obtain ⟨β,hβ⟩ := mem_range_aleph_iff.mpr ha.le
  have hβα : β < α := aleph_lt_aleph.mp (hβ.trans_lt (ht.trans_eq he.symm))
  let T := CardTail a ℵ₀ false
  let I := DeltaCount.Stage (α.card + ℵ₀)
  have size : #T ≤ #I := (tail_size hβ).trans
    ((add_le_add (Ordinal.card_le_card hβα.le) (le_refl ℵ₀)).trans_eq (mk_ord_toType _).symm)
  obtain ⟨e⟩ := (Cardinal.le_def T I).mp size
  have : Nonempty T := by
    obtain ⟨i,_⟩ := tail_hit (s := false) le_rfl le_rfl ha (by simp)
    exact ⟨i⟩
  let b (i : I) := entry (Function.invFun e i)
  have small (i : I) : b i < a := (Function.invFun e i).property.2.1
  obtain ⟨f⟩ := (Cardinal.eq (α := X) (β := DeltaCount.Stage a)).mp
    (hx.trans (mk_ord_toType _).symm)
  let S (i : I) := {x : X | (f x).toOrd.val < (b i).ord}
  refine ⟨S,?_,?_⟩
  · intro i
    let g (x : S i) : DeltaCount.Stage (b i) :=
      Ordinal.ToType.mk ⟨(f x.val).toOrd.val,x.property⟩
    have inj : Function.Injective g := by
      intro x y eq
      have e' := (Ordinal.ToType.mk (o := (b i).ord)).injective eq
      have val := congrArg Subtype.val e'
      exact Subtype.ext (f.injective (Ordinal.ToType.mk.symm.injective (Subtype.ext val)))
    exact (mk_le_of_injective inj).trans_lt ((mk_ord_toType _).trans_lt (small i))
  · intro x
    let c := max (f x).toOrd.val.card ℵ₀
    have hc : c < a := max_lt (Cardinal.lt_ord.mp (f x).toOrd.property) ha
    have hca : succ c < a := (succ_le_of_lt hc).lt_of_ne (lim c).symm
    have hcω : ℵ₀ ≤ succ c := (le_max_right _ _).trans (le_succ _)
    obtain ⟨j,hj⟩ := tail_hit (s := false) hcω hcω hca (by simp)
    refine ⟨e j,?_⟩
    change (f x).toOrd.val < (b (e j)).ord
    unfold b
    rw [Function.leftInverse_invFun e.injective j,hj,Cardinal.lt_ord]
    exact (le_max_left _ _).trans_lt (lt_succ c)

#print axioms nonfixed_index
#print axioms tail_size
#print axioms tail_hit
#print axioms split_limit
end MixedBV
end
