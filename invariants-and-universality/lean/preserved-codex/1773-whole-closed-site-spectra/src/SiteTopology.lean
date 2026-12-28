import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-! Corollary 17.7.3. The domain for closed sets includes the last ordinal.
The set of available stopping coordinates excludes it. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace ClosedSites
open Set Cardinal Ordinal Order Filter
open scoped Classical

variable {δ a : Ordinal.{u}}

def position (j : δ.ToType) := j.toOrd.val

theorem position_bound (j : δ.ToType) : position j < δ := j.toOrd.property

theorem position_mono : StrictMono (position (δ := δ)) :=
  fun _ _ h => Ordinal.ToType.mk.symm.strictMono h

theorem coordinate (ha : a < δ) : ∃ j : δ.ToType, position j = a := by
  let i : Iio δ := ⟨a,ha⟩
  exact ⟨Ordinal.ToType.mk i,congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply i)⟩

def Reaches (T : Set Ordinal.{u}) (a : Ordinal.{u}) := AccPt a (principal T)

theorem reaches_iff {T : Set Ordinal.{u}} :
    Reaches T a ↔ 0 < a ∧ ∀ x < a, ∃ t ∈ T, x < t ∧ t < a := by
  rw [Reaches,SuccOrder.accPt_principal,isMin_iff_eq_bot]
  exact and_congr (not_congr (show a = ⊥ ↔ a = 0 from Iff.rfl) |>.trans
    pos_iff_ne_zero.symm) (by simp only [Set.Nonempty,mem_inter_iff,mem_Ioo])

theorem Reaches.limit {T : Set Ordinal.{u}} (h : Reaches T a) : IsSuccLimit a :=
  AccPt.isSuccLimit h

theorem gap {T : Set Ordinal.{u}} (h : ¬ Reaches T a) (ha : 0 < a) :
    ∃ x < a, ∀ t ∈ T, t < a → t ≤ x := by
  by_contra! hall
  apply h
  refine reaches_iff.mpr ⟨ha,fun x hx => ?_⟩
  obtain ⟨t,ht,u,v⟩ := hall x hx
  exact ⟨t,ht,v,u⟩

/-- A direct neighborhood comparison handles the maximum of the subspace. -/
theorem subspace {C : Set (Iic δ)} {i : Iic δ} :
    AccPt i (principal C) ↔ Reaches (Subtype.val '' C) i.val := by
  rw [Reaches,accPt_iff_nhds,accPt_iff_nhds]
  constructor
  · intro h U hU
    obtain ⟨j,⟨hj,hC⟩,hne⟩ := h (Subtype.val ⁻¹' U)
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
    exact ⟨j.val,⟨hj,j,hC,rfl⟩,fun eq => hne (Subtype.ext eq)⟩
  · intro h U hU
    rw [nhds_subtype,mem_comap] at hU
    obtain ⟨V,hV,sub⟩ := hU
    obtain ⟨_,⟨hv,j,hj,rfl⟩,he⟩ := h V hV
    exact ⟨j,⟨sub hv,hj⟩,fun e => he (congrArg Subtype.val e)⟩

def Admissible (C : Set (Iic δ)) : Prop :=
  IsClosed C ∧ ∀ i ∈ C, ¬ AccPt i (principal C) → i.val.cof = ℵ₀

theorem Admissible.limit {C : Set (Iic δ)} (h : Admissible C) {i : Iic δ} (hi : i ∈ C) :
    IsSuccLimit i.val := by
  by_cases k : AccPt i (principal C)
  · exact (subspace.mp k).limit
  · exact Ordinal.one_lt_cof_iff.mp (one_lt_aleph0.trans_eq (h.2 _ hi k).symm)

def accumulation (S : Set δ.ToType) : Set (Iic δ) :=
  {i | Reaches (position '' S) i.val}

theorem accumulation_closed (S : Set δ.ToType) : IsClosed (accumulation S) := by
  apply isClosed_iff_accPt.mpr
  intro i hi
  obtain ⟨hp,h⟩ := reaches_iff.mp (subspace.mp hi)
  refine reaches_iff.mpr ⟨hp,?_⟩
  intro b hb
  obtain ⟨_,⟨j,hj,rfl⟩,h₁,h₂⟩ := h b hb
  obtain ⟨t,ht,k,l⟩ := (reaches_iff.mp hj).2 b h₁
  exact ⟨t,ht,k,l.trans h₂⟩

/-- Iterate the next-site choice inside the final gap. Its supremum
is again a strict accumulation point and cannot lie inside that gap. -/
theorem isolated_countable (S : Set δ.ToType) {i : Iic δ} (hi : i ∈ accumulation S)
    (iso : ¬ AccPt i (principal (accumulation S))) : i.val.cof = ℵ₀ := by
  obtain ⟨hp,h⟩ := reaches_iff.mp hi
  obtain ⟨b,hb,stop⟩ := gap (mt subspace.mpr iso) hp
  let T := position '' S
  have pick (z : Iio i.val) : ∃ t : Iio i.val, z < t ∧ t.val ∈ T := by
    obtain ⟨t,ht,hzt,htx⟩ := h z.val z.property
    exact ⟨⟨t,htx⟩,hzt,ht⟩
  choose step hs using pick
  let z : Iio i.val := ⟨b,hb⟩
  let f : ℕ → Iio i.val := Nat.rec (motive := fun _ => Iio i.val) (step z) (fun _ => step)
  let g : ℕ → Ordinal.{u} := fun n => (f n).val
  have inc : StrictMono g := strictMono_nat_of_lt_succ (fun n => (hs (f n)).1)
  have member (n : ℕ) : g n ∈ T := by
    cases n with
    | zero => exact (hs z).2
    | succ m => exact (hs (f m)).2
  let y := ⨆ n, g n
  have hby : b < y := lt_of_lt_of_le (show b < g 0 from (hs z).1) (Ordinal.le_iSup g 0)
  have hle : y ≤ i.val := Ordinal.iSup_le_iff.mpr fun n => (f n).property.le
  have equal : y = i.val := by
    by_contra hne
    have hy : Reaches T y := by
      refine reaches_iff.mpr ⟨bot_le.trans_lt hby,?_⟩
      intro x hx
      obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hx
      exact ⟨g n,member n,hn,(inc (Nat.lt_succ_self n)).trans_le (show g n.succ ≤ y from Ordinal.le_iSup g n.succ)⟩
    exact hby.not_ge (stop y ⟨⟨y,hle.trans i.property⟩,hy,rfl⟩ (hle.lt_of_ne hne))
  have cf := Ordinal.lift_cof_iSup inc
  rw [show (⨆ n, g n) = i.val from equal,Order.cof_nat,Cardinal.lift_aleph0] at cf
  exact Cardinal.lift_inj.mp (cf.trans Cardinal.lift_aleph0.symm)

theorem forward (S : Set δ.ToType) : Admissible (accumulation S) :=
  ⟨accumulation_closed S,fun _ => isolated_countable S⟩

end ClosedSites
end
