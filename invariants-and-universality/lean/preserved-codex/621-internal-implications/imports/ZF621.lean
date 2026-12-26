import CohenModel

/-!
Choice-free laws on the public membership language. The two schemes range
over the actual syntax. In particular a predicate in the metatheory cannot
be used directly for separation on the model.
-/

open IU16410
namespace IU621
universe u

structure ZF (M : Sets.{u}) : Prop where
  ext : ∀ a b, (∀ x, M.mem x a ↔ M.mem x b) → a = b
  empty : ∀ x, ¬ M.mem x M.empty
  pair : ∀ a b x, M.mem x (M.pair a b) ↔ x = a ∨ x = b
  union : ∀ a x, M.mem x (M.sUnion a) ↔ ∃ b, M.mem b a ∧ M.mem x b
  power : ∀ a x, M.mem x (M.power a) ↔ M.sub x a
  infinity : M.inductiveSet M.omega ∧ ∀ a, M.inductiveSet a → M.sub M.omega a
  foundation : ∀ a, a ≠ M.empty → ∃ b, M.mem b a ∧ ∀ x, M.mem x b → ¬ M.mem x a
  separation : ∀ (p : Formula) (s : Nat → M.obj) a,
    ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ p.holds M.mem (push x s)
  replacement : ∀ (p : Formula) (s : Nat → M.obj) a,
    (∀ x, M.mem x a → ∃ y, p.holds M.mem (push y (push x s)) ∧
      ∀ z, p.holds M.mem (push z (push x s)) → z = y) →
    ∃ b, ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ p.holds M.mem (push y (push x s))
  application : ∀ f x y, M.atPair f x y → (∀ z, M.atPair f x z → z = y) → M.app f x = y

variable {M : Sets.{u}}

def shift (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i + 1

def rename (r : Nat → Nat) : Formula → Formula
  | .eq i j => .eq (r i) (r j)
  | .mem i j => .mem (r i) (r j)
  | .bot => .bot
  | .imp p q => .imp (rename r p) (rename r q)
  | .all p => .all (rename (shift r) p)

theorem rename_iff (M : Sets.{u}) (p : Formula) (r : Nat → Nat)
    (s t : Nat → M.obj) (w : ∀ i, t (r i) = s i) :
    (rename r p).holds M.mem t ↔ p.holds M.mem s := by
  induction p generalizing r s t with
  | eq i j => simp only [rename, Formula.holds, w]
  | mem i j => simp only [rename, Formula.holds, w]
  | bot => exact Iff.rfl
  | imp p q ih ik => exact imp_congr (ih r s t w) (ik r s t w)
  | all p ih =>
    apply forall_congr'
    intro x
    apply ih (shift r) (push x s) (push x t)
    intro i
    cases i with
    | zero => rfl
    | succ i => exact w i

/-- A context identifies the allowed variable projections. -/
structure Ctx (M : Sets.{u}) where
  env : Type u
  Var : (env → M.obj) → Prop
  const : ∀ a : M.obj, Var (fun _ => a)

namespace Ctx

def nil (M : Sets.{u}) : Ctx M where
  env := PUnit
  Var := fun _ => True
  const := fun _ => trivial

def next (C : Ctx M) : Ctx M where
  env := M.obj × C.env
  Var f := f = Prod.fst ∨ ∃ g, C.Var g ∧ f = fun x => g x.2
  const a := .inr ⟨_, C.const a, rfl⟩

variable {C : Ctx M}

theorem head (C : Ctx M) : C.next.Var Prod.fst := .inl rfl
theorem lift {f : C.env → M.obj} (h : C.Var f) : C.next.Var (fun x => f x.2) :=
  .inr ⟨f, h, rfl⟩

def Pred (C : Ctx M) (P : C.env → Prop) : Prop :=
  ∃ (p : Formula) (v : Nat → C.env → M.obj),
    (∀ i, C.Var (v i)) ∧ ∀ x, p.holds M.mem (fun i => v i x) ↔ P x

variable {P Q : C.env → Prop} {a b : C.env → M.obj}

theorem eq (ha : C.Var a) (hb : C.Var b) : C.Pred (fun x => a x = b x) := by
  refine ⟨.eq 0 1, push a (fun _ => b), ?_, fun _ => Iff.rfl⟩
  rintro (_ | _) <;> assumption

theorem mem (ha : C.Var a) (hb : C.Var b) : C.Pred (fun x => M.mem (a x) (b x)) := by
  refine ⟨.mem 0 1, push a (fun _ => b), ?_, fun _ => Iff.rfl⟩
  rintro (_ | _) <;> assumption

theorem bot (C : Ctx M) : C.Pred (fun _ => False) :=
  ⟨.bot, fun _ _ => M.empty, fun _ => C.const _, fun _ => Iff.rfl⟩

theorem imp (hp : C.Pred P) (hq : C.Pred Q) :
    C.Pred (fun x => P x → Q x) := by
  obtain ⟨p,v,hv,hp⟩ := hp
  obtain ⟨q,w,hw,hq⟩ := hq
  let a (i : Nat) := if i % 2 = 0 then v (i/2) else w (i/2)
  refine ⟨.imp (rename (fun i => i*2) p) (rename (fun i => i*2+1) q), a, ?_, ?_⟩
  · intro i
    dsimp [a]
    split
    · apply hv
    · apply hw
  · intro x
    apply imp_congr
    · refine Iff.trans (rename_iff M p (fun i => i*2) _ _ ?_) (hp x)
      intro i
      dsimp [a]
      rw [ite_eq_left (by omega), show i * 2 / 2 = i by omega]
    · refine Iff.trans (rename_iff M q (fun i => i*2+1) _ _ ?_) (hq x)
      intro i
      dsimp [a]
      rw [ite_eq_right (by omega), show (i * 2 + 1) / 2 = i by omega]

theorem all {R : C.env → M.obj → Prop} (h : C.next.Pred (fun x => R x.2 x.1)) :
    C.Pred (fun x => ∀ y, R x y) := by
  classical
  obtain ⟨p,v,hv,hp⟩ := h
  have cut (i : Nat) : ∃ (f : C.env → M.obj) (j : Nat), C.Var f ∧
      ((j = 0 ∧ v i = Prod.fst) ∨ (j = i+1 ∧ v i = fun t => f t.2)) := by
    rcases hv i with h | ⟨f,hf,h⟩
    · exact ⟨_,0,C.const M.empty,.inl ⟨rfl,h⟩⟩
    · exact ⟨_,i+1,hf,.inr ⟨rfl,h⟩⟩
  let w := fun i => (cut i).choose
  let r := fun i => (cut i).choose_spec.choose
  have hw := fun i => (cut i).choose_spec.choose_spec
  refine ⟨.all (rename r p), w, fun i => (hw i).1, ?_⟩
  intro x
  apply forall_congr'
  intro y
  refine Iff.trans (rename_iff M p r _ _ ?_) (hp (y,x))
  intro i
  change push y (fun j => w j x) (r i) = v i (y,x)
  rcases (hw i).2 with ⟨he,hf⟩ | ⟨he,hf⟩
  · change r i = 0 at he
    rw [he, hf]
    rfl
  · change r i = i+1 at he
    rw [he,hf]
    rfl

theorem congr (hp : C.Pred P) (e : ∀ x, P x ↔ Q x) : C.Pred Q := by
  obtain ⟨p,v,hv,hp⟩ := hp
  exact ⟨p,v,hv,fun x => (hp x).trans (e x)⟩

theorem neg (hp : C.Pred P) : C.Pred (fun x => ¬P x) := imp hp (C.bot)

theorem conj (hp : C.Pred P) (hq : C.Pred Q) : C.Pred (fun x => P x ∧ Q x) :=
  congr (neg (imp hp (neg hq))) (fun _ => by simp)

theorem disj (hp : C.Pred P) (hq : C.Pred Q) : C.Pred (fun x => P x ∨ Q x) :=
  congr (imp (neg hp) hq) (fun _ => by exact Classical.or_iff_not_imp_left.symm)

theorem iff (hp : C.Pred P) (hq : C.Pred Q) : C.Pred (fun x => P x ↔ Q x) :=
  congr (conj (imp hp hq) (imp hq hp)) (fun _ => iff_iff_implies_and_implies.symm)

theorem ex {R : C.env → M.obj → Prop} (h : C.next.Pred (fun x => R x.2 x.1)) :
    C.Pred (fun x => ∃ y, R x y) :=
  congr (neg (all (R := fun x y => ¬ R x y) (neg h))) (fun _ => by simp)

end Ctx
end IU621
