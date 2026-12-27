import IntegralEntry1636

/-! Each named group embeds into the Boolean reduced power of the
common cyclic sum. The map is faithful under every further restriction. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1632 IU1645 Sec
open scoped Classical
variable {A M N : Type} [CompleteBooleanAlgebra A] [AddCommGroup M] [AddCommGroup N]
    {p : A} {G : GroupName A lam} {h : G.abelian ⊤}

def secSpace (h : G.abelian ⊤) : Space A (Sec h) where
  eq x y := x.val.agree y.val
  refl := le_top.trans (Index.agree_self _).ge
  symm := fun e => rev e
  trans := Test.trans
  add := fun e g => add_at e g
  mix a f := ⟨a.mix (fun i => (f i).val),a.total.ge.trans (iSup_le fun i =>
    h.1.ext _ le_top _ _ (le_top.trans (f i).mem) (rev (a.mix_at _ i)))⟩
  atMix a _f i := a.mix_at _ i

structure Map (S : Space A M) (T : Space A N) where
  run : M → N
  faithful : ∀ {p x y}, p ≤ S.eq x y ↔ p ≤ T.eq (run x) (run y)
  add : ∀ {p : A} (x y : M), p ≤ T.eq (run (x+y)) (run x + run y)

namespace Map
variable {S : Space A M} {T : Space A N} (f : Map S T)

theorem zero : p ≤ T.eq (f.run 0) 0 := by
  have e := T.sub (T.symm (f.add (p := p) 0 0)) (T.refl (x := f.run 0))
  simpa only [zero_add,add_sub_cancel_right,sub_self] using e

theorem neg (x : M) : p ≤ T.eq (f.run (-x)) (-f.run x) := by
  have e := T.trans (T.symm (f.add (p := p) (-x) x)) (by rw [neg_add_cancel];exact f.zero)
  simpa only [add_sub_cancel_right,zero_sub] using T.sub e (T.refl (x := f.run x))

theorem scale (x : M) (k : ℤ) : p ≤ T.eq (f.run (k • x)) (k • f.run x) := by
  have hn (n : ℕ) : p ≤ T.eq (f.run (n • x)) (n • f.run x) := by
    induction n with
    | zero => rw [zero_smul,zero_smul];exact f.zero
    | succ n ih =>
      rw [succ_nsmul,succ_nsmul]
      exact T.trans (f.add _ _) (T.add ih T.refl)
  cases k with
  | ofNat n =>
    change p ≤ T.eq (f.run ((n : ℤ) • x)) ((n : ℤ) • f.run x)
    rw [natCast_zsmul,natCast_zsmul];exact hn n
  | negSucc n =>
    rw [Int.negSucc_eq,← Nat.cast_succ,neg_smul,neg_smul,natCast_zsmul,natCast_zsmul]
    exact T.trans (f.neg _) (T.neg (hn _))

theorem word {J : Type} (g : J → M) (u : Word J) :
    p ≤ T.eq (f.run (eval g u)) (eval (f.run ∘ g) u) := by
  induction u using Finsupp.induction with
  | zero => rw [map_zero,map_zero];exact f.zero
  | single_add i k w _ _ ih =>
    rw [map_add,map_add,eval_one,eval_one]
    exact T.trans (f.add _ _) (T.add (f.scale _ _) ih)

def diag : Map S T.reduced where
  run x _ := f.run x
  faithful := f.faithful.trans T.diagonal.symm
  add := fun x y => T.diagonal.mpr (f.add x y)

end Map

abbrev Row (A : Type) [CompleteBooleanAlgebra A] := ℕ → Part A
abbrev inner (A : Type) [CompleteBooleanAlgebra A] := (discrete A Block).reduced
abbrev outer (A : Type) [CompleteBooleanAlgebra A] := (inner A).reduced

namespace Exhaustion
variable (D : Exhaustion h) (f : ℕ → Key → Pt A)
def stream (x : Sec h) : Row A := fun n => (D.step n).entry (f n) x

theorem faithful {x y : Sec h} :
    p ≤ x.val.agree y.val ↔ p ≤ (inner A).eq (D.stream f x) (D.stream f y) := by
  have hx : p ≤ _ := le_top.trans (D.total x).ge
  have hy : p ≤ _ := le_top.trans (D.total y).ge
  constructor
  · intro he
    refine both hx hy fun n => ?_
    exact ((D.step n).compare (f n) (inf_le_left.trans inf_le_right) inf_le_right).mp
      (inf_le_left.trans (inf_le_left.trans he))
  · intro he
    have hm : p ≤ eventually (fun n =>
        (D.step n).contains x ⊓ (D.step n).contains y) :=
      both hx hy (fun _ => le_inf (inf_le_left.trans inf_le_right) inf_le_right)
    have hh : p ≤ eventually (fun _ => x.val.agree y.val) := both hm he fun n =>
      ((D.step n).compare (f n) (inf_le_left.trans (inf_le_right.trans inf_le_left))
        (inf_le_left.trans (inf_le_right.trans inf_le_right))).mpr inf_le_right
    exact hh.trans (iSup_le fun m => iInf₂_le m le_rfl)

def embedding : Map (secSpace h) (inner A) where
  run := D.stream f
  faithful := D.faithful f
  add := fun x y => both (le_top.trans (D.total x).ge) (le_top.trans (D.total y).ge)
    (fun n => (D.step n).sum_at (f n) (inf_le_left.trans inf_le_right) inf_le_right)
end Exhaustion
end IU.Model1636.Integral
