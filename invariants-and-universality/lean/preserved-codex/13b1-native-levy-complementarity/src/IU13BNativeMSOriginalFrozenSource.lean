import IU13BNativeNumericGameProjection
import IU13BNativeRawNORSupport
import IU13BNativeFiniteInclusion
import IU13BNativeFreezeActualTwo
import IU13BNativeFrozenNORArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate IU13B1.Skipped

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}} {π κ : M.obj}

private theorem frozen_game_tree_with_book {P : M.obj → M.obj → Prop}
    (grid : Grid M π) (h : Two M P) (cap : M.sub M.omegaOne κ) :
    ∃ A I v B D L K x C, Codebook M A I v B D ∧ M.mem x A ∧ (∀ l r, real M l → real M r →
        (P l r ↔ GameTreeProjects M π κ C l r)) ∧
      (∀ (E : ZFCModel.{0}) (e : Inclusion M E), E.sub E.omegaOne (e.j κ) →
        ∀ l r, (FrozenGame E (e.j π) (e.j (M.succ M.two)) (e.j A) (e.j I) (e.j v)
          (e.j B) (e.j D) (e.j L) (e.j K) (e.j x) l r ↔
          GameTreeProjects E (e.j π) (e.j κ) (e.j C) l r)) := by
  classical
  obtain ⟨F,ev,law⟩ := h
  obtain ⟨G,reg,unpack⟩ := unpack_registers M π
  let third := M.succ M.two
  obtain ⟨U,bb,bread⟩ := ev _ _ _ _ (reg M.empty) (reg M.one) (reg M.two) (reg third)
  obtain ⟨A,L,K,x,_,f,_,program,root,liter⟩ := circuit_of_borel bb
  obtain ⟨I,v,B,D,book⟩ := codebook_exists program.1
  obtain ⟨q,pair⟩ := pairing_exists M
  have nw₀ := M.laws.infinity.1.1
  have nw₁ := M.laws.infinity.1.2 _ nw₀
  have nw₂ := M.laws.infinity.1.2 _ nw₁
  have nw₃ : M.mem third M.omega := M.laws.infinity.1.2 _ nw₂
  obtain ⟨C,base,lift⟩ := frozen_ordinal_tree grid pair nw₃ book root false cap
  have memNe {u v : M.obj} : M.mem u v → u ≠ v := by
    intro m e
    subst v
    exact IU16410.not_self M _ m
  have e₀ : M.empty ≠ third := (M.succ_ne _).symm
  have e₁ : M.one ≠ third :=
    memNe ((M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl))))
  have e₂ : M.two ≠ third := memNe ((M.mem_succ _ _).mpr (.inr rfl))
  have rawRead (l r z a w raw : M.obj) (lR : real M l) (rR : real M r) (zR : real M z)
      (wR : real M w) (rawR : real M raw) (inp : Inputs M π l r z a)
      (put : PutRow M M.omega π third a w raw) : Lit M A L K raw x ↔ F l r z w := by
    have a₀ : IU13B1.Skipped.Row M π a M.empty l := fun n nw => (inp _ nw).1
    have a₁ : IU13B1.Skipped.Row M π a M.one r := fun n nw => (inp _ nw).2.1
    have a₂ : IU13B1.Skipped.Row M π a M.two z := fun n nw => (inp _ nw).2.2
    have h₀ := unpack _ _ _ lR rawR (put_row_retains grid put e₀ a₀)
    have h₁ := unpack _ _ _ rR rawR (put_row_retains grid put e₁ a₁)
    have h₂ := unpack _ _ _ zR rawR (put_row_retains grid put e₂ a₂)
    have h₃ := unpack _ _ _ wR rawR (put_row_written grid nw₃ put)
    exact (liter _ rawR).symm.trans (by simpa only [h₀,h₁,h₂,h₃] using bread raw rawR)
  have reject (l r z a : M.obj) (lR : real M l) (rR : real M r)
      (zR : real M z) (aR : real M a) (inp : Inputs M π l r z a) :
      FrozenRejects M π third A I v B D L K x false a ↔ ∃ w, real M w ∧ ¬F l r z w := by
    constructor
    · rintro ⟨w,b,raw,wR,bm,put,yes,read⟩
      have rawR : real M raw := (M.laws.power_spec _ _).mpr (fun _ h => ((put _).mp h).1)
      exact ⟨w,wR,fun matrix => read ((actual_certificate_reads_lit book program bm yes _ root).mpr
        ((rawRead _ _ _ _ _ _ lR rR zR wR rawR inp put).mpr matrix))⟩
    · rintro ⟨w,wR,no⟩
      obtain ⟨raw,rawR,put⟩ := put_row_exists M π third a w
      have notLit : ¬Lit M A L K raw x :=
        fun hit => no ((rawRead _ _ _ _ _ _ lR rR zR wR rawR inp put).mp hit)
      obtain ⟨_,settled,_⟩ := solved program K raw
      obtain ⟨b,bm,yes,_⟩ := actual_certificate_of_settled book rawR settled
      have rd := actual_certificate_reads_lit book program bm yes
      exact ⟨w,b,raw,wR,bm,put,yes,fun read => notLit ((rd _ root).mp read)⟩
  refine ⟨A,I,v,B,D,L,K,x,C,book,root,?_,?_⟩
  · intro l r lR rR
    refine (law _ _ lR rR).trans ⟨?_ ,?_⟩
    · rintro ⟨z,zR,all⟩
      obtain ⟨a,aR,inp,_⟩ := four_rows grid l r z M.empty
      have no := fun b => let ⟨w,wR,n⟩ := (reject _ _ _ _ lR rR zR aR inp).mp b
        n (all _ wR)
      obtain ⟨r',f,rR',b⟩ := (base _ aR).mp no
      exact ⟨z,a,r',f,zR,aR,rR',inp,b⟩
    · rintro ⟨z,a,r',f,zR,aR,rR',inp,b⟩
      have no := (base _ aR).mpr ⟨r',f,rR',b⟩
      exact ⟨z,zR,fun w wR => Classical.byContradiction (fun n =>
        no ((reject _ _ _ _ lR rR zR aR inp).mpr ⟨w,wR,n⟩))⟩
  · intro E e ec l r
    constructor
    · rintro ⟨z,a,zR,aR,inp,no⟩
      obtain ⟨r',f,rR',b⟩ := (lift E e ec a aR).mp no
      exact ⟨z,a,r',f,zR,aR,rR',inp,b⟩
    · rintro ⟨z,a,r',f,zR,aR,rR',inp,b⟩
      exact ⟨z,a,zR,aR,inp,(lift E e ec a aR).mpr ⟨r',f,rR',b⟩⟩


private theorem numeric_frozen_game_congr {i q S A I v B D L K x l r : M.obj}
    (h : ∀ a b, real M a → M.Map b M.omega M.omega →
      (NumericFrozenTest M q S false a b ↔ FrozenTest M A I v B D L K x false a b)) :
    NumericGame M π i q S l r ↔ FrozenGame M π i A I v B D L K x l r := by
  refine exists_congr fun z => exists_congr fun a =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => not_congr ?_
  refine exists_congr fun w => exists_congr fun b => exists_congr fun r =>
    and_congr_right fun _ => and_congr_right fun bm => and_congr_right fun raw => ?_
  have rr : real M r := (M.laws.power_spec _ _).mpr (fun j h => ((raw j).mp h).1)
  exact h _ _ rr bm

/-- The actual ground payoff and its precise receiving-model projection
use one fixed original natural-coded matrix, not opaque old truth sets. -/
theorem numeric_game_tree_of_two_retains_original_source {P : M.obj → M.obj → Prop}
    (grid : Grid M π) (h : Two M P) (cap : M.sub M.omegaOne κ) :
    ∃ q S C A I v B D L K x, Pairing M q ∧ real M S ∧ Codebook M A I v B D ∧ M.mem x A ∧
      (∀ (E : ZFCModel.{0}) (e : Inclusion M E) a b, real E a → E.Map b E.omega E.omega →
        ∀ sign, NumericFrozenTest E (e.j q) (e.j S) sign a b ↔
          FrozenTest E (e.j A) (e.j I) (e.j v) (e.j B) (e.j D) (e.j L) (e.j K) (e.j x) sign a b) ∧
      (∀ l r, real M l → real M r → (P l r ↔ GameTreeProjects M π κ C l r)) ∧
      (∀ (E : ZFCModel.{0}) (e : Inclusion M E), E.sub E.omegaOne (e.j κ) →
        ∀ l r, (NumericGame E (e.j π) (e.j (M.succ M.two)) (e.j q) (e.j S) l r ↔
          GameTreeProjects E (e.j π) (e.j κ) (e.j C) l r)) := by
  obtain ⟨A,I,v,B,D,L,K,x,C,book,root,base,lift⟩ := frozen_game_tree_with_book grid h cap
  obtain ⟨q,pair⟩ := pairing_exists M
  obtain ⟨S,rbook,_,num⟩ := native_frozen_nor_arithmetic (L := L) (K := K) pair book root
  refine ⟨q,S,C,A,I,v,B,D,L,K,x,pair,rbook.1,book,root,num,base,?_⟩
  intro E e b l r
  exact (numeric_frozen_game_congr (fun a b ar bm => num E e a b ar bm false)).trans
    (lift _ e b l r)

theorem actual_old_support_table_reads_all_finite_prefixes {A I z B D L K x T : M.obj}
    (book : Codebook M A I z B D)
    (table : ∀ n u s, M.mem n M.omega → M.sub u n → M.Map s n M.omega →
      (M.atPair T (M.ordered n u) s ↔
        NORPrefix M M.omega A L K I z B D n u s ∧ SignedPrefix M I z x s false)) :
    ∀ (E : ZFCModel.{0}) (e : Inclusion M E) n u s, E.mem n E.omega → E.sub u n →
      E.Map s n E.omega →
      (E.atPair (e.j T) (E.ordered n u) s ↔ NORPrefix E E.omega (e.j A) (e.j L)
        (e.j K) (e.j I) (e.j z) (e.j B) (e.j D) n u s ∧
        SignedPrefix E (e.j I) (e.j z) (e.j x) s false) := by
  intro E e n u s nw un sm
  obtain ⟨n,nOld,rfl⟩ := (e.members _ _).mp (e.natural.symm ▸ nw)
  obtain ⟨u,us,_,rfl⟩ := inclusion_finite_old e un (finite_of_le (sub_bound un) nw)
  obtain ⟨s,smap,rfl⟩ := inclusion_finite_map_old e nOld (e.natural.symm ▸ sm)
  exact old_support_table_read e book false table nOld us smap

end IU13B1.NativeProjection
