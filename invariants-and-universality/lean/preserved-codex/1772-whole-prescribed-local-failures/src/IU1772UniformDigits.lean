import IU1772HullProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
open IUActualGroundForcing ZFSet Thin Spines Hulls
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S B Z₀ Q Γ Ξ Ω Δ : ZFSet.{u}}


def num : Nat → ZFSet.{u}
  | 0 => ∅
  | i+1 => insert (num i) (num i)

theorem num_step (i : Nat) : Step (num.{u} i) (num (i+1)) :=
  ⟨mem_insert _ _,fun _ h => mem_insert_of_mem _ h,fun _ h => (mem_insert_iff.mp h).symm⟩

theorem step_one (h : Step i j) : j = insert i i := by
  apply ZFSet.ext
  intro x
  rw [mem_insert_iff]
  exact ⟨fun k => (h.2.2 _ k).symm,fun k => k.elim (fun e => e.symm ▸ h.1) (fun l => h.2.1 _ l)⟩

theorem digit_in (o : OrdinalSet t) (high : High t t) (xt : x ∈ t) (i : Nat) : num i ∈ t := by
  induction i with
  | zero => exact empty_stage o xt
  | succ i ih =>
    obtain ⟨y,l,b⟩ := ordinal_step o ih (high _ ih)
    rw [step_one b] at l
    exact l

theorem digit_lt {i j : Nat} (h : i < j) : num.{u} i ∈ num j := by
  induction j with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
    · exact (num_step _).1
    exact (num_step _).2.1 _ (ih l)

theorem digit_inj {i j : Nat} (h : num.{u} i = num j) : i = j := by
  rcases lt_trichotomy i j with l|e|l
  · have p : num.{u} j ∈ num j := by have p := digit_lt.{u} l; rw [h] at p; exact p
    exact (mem_asymm p p).elim
  · exact e
  have p : num.{u} i ∈ num i := by have p := digit_lt.{u} l; rw [← h] at p; exact p
  exact (mem_asymm p p).elim

def Digits (O : ZFSet.{u}) :=
  OrdinalSet O ∧ ∀ x, x ∈ O ↔ ∃ i, x = num i

theorem Digits.mem (o : Digits O) (i : Nat) : num i ∈ O := (o.2 _).mpr ⟨i,rfl⟩

theorem finite_digit (h : FiniteOrdinal x) : ∃ i, x = num i := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    by_cases p : Nonvoid x
    · obtain ⟨j,l,s⟩ := h.2.1 p
      obtain ⟨i,k⟩ := ih _ l ⟨h.1.sub l,h.2.2 _ l,fun a b => h.2.2 _ (h.1.1 _ l _ b)⟩
      subst j
      exact ⟨i+1,step_one s⟩
    exact ⟨0,(eq_empty x).mpr fun y m => p ⟨y,m,rfl⟩⟩

theorem digits (W : Space N) (tm : t ∈ N) (ot : OrdinalSet t) (high : High t t)
    (xt : x ∈ t) : ∃ O ∈ N, Digits O ∧ O ⊆ t := by
  let O := ZFSet.sep FiniteOrdinal t
  have m : O ∈ N := sep_mem W tm (two tm tm) _ (Test.FiniteOrdinal W input)
  have sub : O ⊆ t := fun _ h => (mem_sep.mp h).1
  have down (a) (h : a ∈ O) (b) (k : b ∈ a) : b ∈ O := by
    obtain ⟨at',o,_,g⟩ := mem_sep.mp h
    exact mem_sep.mpr ⟨ot.1 _ at' _ k,o.sub k,g _ k,fun _ l => g _ (o.1 _ k _ l)⟩
  refine ⟨O,m,⟨⟨down,fun _ h => ot.2.1 _ (sub h),
    fun _ h _ k => ot.2.2 _ (sub h) _ (sub k)⟩,fun a =>
    ⟨fun k => finite_digit (mem_sep.mp k).2,?_⟩⟩,sub⟩
  rintro ⟨i,rfl⟩
  have p := digit_in ot high xt
  induction i with
  | zero =>
    exact mem_sep.mpr ⟨p 0,ot.sub (p 0),fun ⟨x,h,_⟩ => (notMem_empty x h).elim,
      fun _ h => (notMem_empty _ h).elim⟩
  | succ j ih =>
    have a := (mem_sep.mp ih).2
    refine mem_sep.mpr ⟨p _,ot.sub (p _),fun _ => ⟨_,(num_step j).1,num_step j⟩,?_⟩
    exact fun i l => ((num_step j).2.2 _ l).elim (fun k => a.2.2 _ k) (fun e => e.symm ▸ a.2.1)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end
