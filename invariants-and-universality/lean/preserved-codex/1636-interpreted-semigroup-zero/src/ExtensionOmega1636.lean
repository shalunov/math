import ExtensionSuccessor1636

/-! The least inductive set really is the checked first infinite
ordinal, including all its nonconstant names. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A) {p : A}

theorem extB {x y : Name A} (h : ∀ z, mem z x = mem z y) : p ≤ beq x y := by
  rw [beq_iff]
  exact le_inf (le_iInf fun i => le_himp_iff.mpr
    (inf_le_right.trans ((entry_mem x i).trans_eq (h _))))
    (le_iInf fun i => le_himp_iff.mpr
    (inf_le_right.trans ((entry_mem y i).trans_eq (h _).symm)))

theorem finite_name (n : ℕ) : p ≤ beq (vn n) (oname n) := by
  suffices (⊤ : A) ≤ beq (vn n) (oname n) from le_top.trans this
  induction n with
  | zero =>
    apply extB
    intro z
    rw [Nat.cast_zero,oname,checkedRoster_mem,vn,mem]
    exact le_antisymm (iSup_le fun i => nomatch i)
      (iSup_le fun i => (not_lt_zero (show i.toOrd.val < (0 : Ordinal) from i.toOrd.property)).elim)
  | succ n ih =>
    apply extB
    intro z
    rw [vn,mem_insertTop,Nat.cast_add_one]
    have h := (Stable.eq' z).cut ih
    have k := (Stable.has z).cut ih
    rw [top_inf_eq,top_inf_eq] at h k
    rw [h,k]
    apply le_antisymm
    · apply sup_le (member (revN le_rfl) (ord_in (Order.lt_succ _)))
      exact on_ord (Stable.inside _) _ (fun _ hlt =>
        ord_in (hlt.trans (Order.lt_succ _))) le_rfl
    · rw [oname,oname,checkedRoster_mem]
      refine iSup_le fun i => ?_
      rcases (Order.lt_succ_iff.mp (show i.toOrd.val < Order.succ (n : Ordinal) from
        i.toOrd.property)).eq_or_lt with he|hl
      · rw [ordLabel,he];exact le_sup_left
      · exact (member (revN le_rfl) (ord_in hl)).trans le_sup_right

theorem omega_at : omega U = card U ℵ₀ := by
  rw [card,ord_aleph0]
  refine ext U fun x => ?_
  obtain ⟨z,rfl⟩ := onto U x
  rw [omega,ordinal,mem_obj,mem_obj,list_mem]
  refine iff_of_eq (congrArg U.holds (le_antisymm (iSup_le fun n =>
    member (revN (transN le_rfl (finite_name n))) (ord_in (Ordinal.lt_omega0.mpr ⟨n,rfl⟩))) ?_))
  rw [checkedRoster_mem]
  refine iSup_le fun i => ?_
  obtain ⟨n,e⟩ := Ordinal.lt_omega0.mp (show i.toOrd.val < Ordinal.omega0 from i.toOrd.property)
  rw [ordLabel,e]
  exact le_iSup_of_le n (transN le_rfl (revN (finite_name n)))

theorem omega_successor : Order.succ ℵ₀ = nu := by
  rw [← aleph_zero,succ_aleph,zero_add]

def Alephs (U : Ultra A) :=
  omega U = card U ℵ₀ ∧ IsOrd (omega U) ∧ Initial (omega U) ∧
  Next (omega U) (card U nu) ∧ Next (card U nu) (card U lam) ∧
  Next (card U lam) (card U theta)

theorem alephs (h : Arithmetic U) : Alephs U := by
  have step {a b : Cardinal.{0}} (ha : ℵ₀ ≤ a) (he : Order.succ a = b) :
      Next (card U a) (card U b) := by
    subst b
    exact successor U (h.1 _ (ha.trans (Order.lt_succ _).le))
  unfold Alephs
  rw [omega_at]
  exact ⟨rfl,is_ordinal U _,h.1 _ le_rfl,step le_rfl omega_successor,
    step (aleph0_le_aleph _) succ_nu,step (aleph0_le_aleph _) Mixed.successor⟩
end IU.Model1636.Extension
