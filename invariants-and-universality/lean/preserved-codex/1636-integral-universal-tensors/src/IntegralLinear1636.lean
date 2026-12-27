import IntegralRoster1636

/-! Additivity relative to Boolean equality. Maps on the cyclic
sum are obtained by extending tables killed by the relevant orders. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1631 IU1632 IU1645
open scoped Classical
variable {A M N R J : Type} [CompleteBooleanAlgebra A] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup R] {p : A} {S : Space A M} {T : Space A N} {U : Space A R}

structure Linear (S : Space A M) (T : Space A N) (f : M → N) : Prop where
  congr : ∀ {p x y}, p ≤ S.eq x y → p ≤ T.eq (f x) (f y)
  add : ∀ {p : A} (x y : M), p ≤ T.eq (f (x+y)) (f x + f y)

namespace Linear
variable {f : M → N} (l : Linear S T f)
include l

theorem zero : p ≤ T.eq (f 0) 0 := by
  have e := T.sub (T.symm (l.add (p := p) 0 0)) (T.refl (x := f 0))
  simpa only [zero_add,add_sub_cancel_right,sub_self] using e

theorem neg (x : M) : p ≤ T.eq (f (-x)) (-f x) := by
  have e := T.trans (T.symm (l.add (p := p) (-x) x)) (by rw [neg_add_cancel];exact l.zero)
  simpa only [add_sub_cancel_right,zero_sub] using T.sub e (T.refl (x := f x))

theorem scale (x : M) (k : ℤ) : p ≤ T.eq (f (k • x)) (k • f x) := by
  have hn (n : ℕ) : p ≤ T.eq (f (n • x)) (n • f x) := by
    induction n with
    | zero => rw [zero_smul,zero_smul];exact l.zero
    | succ n ih =>
      rw [succ_nsmul,succ_nsmul]
      exact T.trans (l.add _ _) (T.add ih T.refl)
  cases k with
  | ofNat n =>
    change p ≤ T.eq (f ((n : ℤ) • x)) ((n : ℤ) • f x)
    rw [natCast_zsmul,natCast_zsmul];exact hn n
  | negSucc n =>
    rw [Int.negSucc_eq,← Nat.cast_succ,neg_smul,neg_smul,natCast_zsmul,natCast_zsmul]
    exact T.trans (l.neg _) (T.neg (hn _))

theorem word (g : J → M) (u : Word J) :
    p ≤ T.eq (f (eval g u)) (eval (f ∘ g) u) := by
  induction u using Finsupp.induction with
  | zero => rw [map_zero,map_zero];exact l.zero
  | single_add i k w _ _ ih =>
    rw [map_add,map_add,eval_one,eval_one]
    exact T.trans (l.add _ _) (T.add (l.scale _ _) ih)

theorem kill {x : M} {k : ℤ} (he : p ≤ S.eq (k • x) 0) : p ≤ T.eq (k • f x) 0 :=
  T.trans (T.symm (l.scale _ _)) (T.trans (l.congr he) l.zero)

theorem comp {g : N → R} (r : Linear T U g) : Linear S U (g ∘ f) :=
  ⟨fun h => r.congr (l.congr h),fun x y => U.trans (r.congr (l.add x y)) (r.add _ _)⟩

end Linear

theorem Map.linear (f : Map S T) : Linear S T f.run :=
  ⟨fun h => f.faithful.mp h,f.add⟩

structure Bi (S : Space A M) (T : Space A N) (U : Space A R) (b : M → N → R) : Prop where
  left : ∀ y, Linear S U (fun x => b x y)
  right : ∀ x, Linear T U (b x)

theorem Bi.congr {b : M → N → R} (l : Bi S T U b) {x y z t}
    (he : p ≤ S.eq x y) (hf : p ≤ T.eq z t) : p ≤ U.eq (b x z) (b y t) :=
  U.trans ((l.left z).congr he) ((l.right y).congr hf)

def repr (x : Block) : Word Cell :=
  (QuotientAddGroup.mk_surjective (s := relations) x).choose

theorem proj_repr (x : Block) : proj (repr x) = x :=
  (QuotientAddGroup.mk_surjective (s := relations) x).choose_spec

def Killed (S : Space A M) (f : Cell → M) : Prop :=
  ∀ j : Cell, ⊤ ≤ S.eq ((ord j.1 : ℤ) • f j) 0

def applyBlock (f : Cell → M) (x : Block) := eval f (repr x)

variable {f : Cell → M}
theorem Killed.atWord (h : Killed S f) (u : Word Cell) :
    p ≤ S.eq (applyBlock f (proj u)) (eval f u) := by
  apply S.cancel
  rw [applyBlock,← map_sub]
  refine S.vanish fun j _ => ?_
  obtain ⟨a,ha⟩ := block_eq.mp (proj_repr (proj u)) j
  rw [Finsupp.sub_apply,ha,mul_comm,mul_smul]
  simpa only [smul_zero] using S.scale ((le_top : p ≤ ⊤).trans (h j)) a

theorem Killed.onUnit (h : Killed S f) (j : Cell) :
    p ≤ S.eq (applyBlock f (unitCell j)) (f j) := by
  have e := h.atWord (p := p) (Finsupp.single j 1)
  rw [eval_one,one_smul] at e
  exact e

theorem Killed.add (h : Killed S f) (x y : Block) :
    p ≤ S.eq (applyBlock f (x+y)) (applyBlock f x + applyBlock f y) := by
  have e := h.atWord (p := p) (repr x + repr y)
  rw [map_add,proj_repr,proj_repr,map_add] at e
  exact e

theorem word_add (S : Space A M) {f g h : J → M} (u : Word J)
    (he : ∀ i, p ≤ S.eq (f i) (g i+h i)) :
    p ≤ S.eq (eval f u) (eval g u + eval h u) := by
  induction u using Finsupp.induction with
  | zero => rw [map_zero,map_zero,map_zero,zero_add];exact S.refl
  | single_add i k w _ _ ih =>
    rw [map_add,map_add,map_add,eval_one,eval_one,eval_one,add_add_add_comm (k • g i),
      ← smul_add]
    exact S.add (S.scale (he i) k) ih

theorem word_kill (S : Space A M) {f : J → M} (u : Word J) (k : ℤ)
    (he : ∀ i, p ≤ S.eq (k • f i) 0) : p ≤ S.eq (k • eval f u) 0 := by
  rw [← map_zsmul]
  refine S.vanish fun i _ => ?_
  rw [Finsupp.smul_apply,smul_eq_mul,mul_comm,mul_smul]
  simpa only [smul_zero] using S.scale (he i) (u i)
end IU.Model1636.Integral
