import TermModel1634

/-! Executable code constructors. The proof fields certify the interpretation
in every structure, independently of any theory. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1634.Syntax
open IU16410 IU16410.Hull

structure Word (x : Expr) where
  term : Term
  correct : ∀ M s, term.val M s = x M s

structure Code (P : Pred) where
  test : Test
  correct : ∀ M s, test.eval M s ↔ P M s

variable {x y : Expr} {P R : Pred}

namespace Word
def index (i : Nat) : Word (fun _ s => s i) := ⟨.var i,fun _ _ => rfl⟩
def empty : Word (fun M _ => M.empty) := ⟨.empty,fun _ _ => rfl⟩
def omega : Word (fun M _ => M.omega) := ⟨.omega,fun _ _ => rfl⟩
def omegaOne : Word (fun M _ => M.omegaOne) := ⟨.omegaOne,fun _ _ => rfl⟩
def omegaTwo : Word (fun M _ => M.omegaTwo) := ⟨.omegaTwo,fun _ _ => rfl⟩
def K : Word (fun M _ => M.K) := ⟨.K,fun _ _ => rfl⟩
def pair (a : Word x) (b : Word y) : Word (fun M s => M.pair (x M s) (y M s)) :=
  ⟨.pair a.term b.term,fun M s => by rw [Term.val,a.correct,b.correct]⟩
def app (a : Word x) (b : Word y) : Word (fun M s => M.app (x M s) (y M s)) :=
  ⟨.app a.term b.term,fun M s => by rw [Term.val,a.correct,b.correct]⟩
def union (a : Word x) : Word (fun M s => M.sUnion (x M s)) :=
  ⟨.union a.term,fun M s => by rw [Term.val,a.correct]⟩
def power (a : Word x) : Word (fun M s => M.power (x M s)) :=
  ⟨.power a.term,fun M s => by rw [Term.val,a.correct]⟩
end Word

namespace Code
def mem (a : Word x) (b : Word y) : Code (fun M s => M.mem (x M s) (y M s)) :=
  ⟨.mem a.term b.term,fun M s => by rw [Test.eval,a.correct,b.correct]⟩
def eq (a : Word x) (b : Word y) : Code (fun M s => x M s = y M s) :=
  ⟨.eq a.term b.term,fun M s => by rw [Test.eval,a.correct,b.correct]⟩
def imp (a : Code P) (b : Code R) : Code (fun M s => P M s → R M s) :=
  ⟨.imp a.test b.test,fun M s => imp_congr (a.correct M s) (b.correct M s)⟩
def neg (a : Code P) : Code (fun M s => ¬P M s) :=
  ⟨.imp a.test .bot,fun M s => not_congr (a.correct M s)⟩
def changeTo (a : Code P) (h : ∀ M s, P M s ↔ R M s) : Code R :=
  ⟨a.test,fun M s => (a.correct M s).trans (h M s)⟩
def both (a : Code P) (b : Code R) : Code (fun M s => P M s ∧ R M s) :=
  (a.imp b.neg).neg.changeTo fun _ _ => by tauto
def either (a : Code P) (b : Code R) : Code (fun M s => P M s ∨ R M s) :=
  (a.neg.imp b).changeTo fun _ _ => by tauto
def iff (a : Code P) (b : Code R) : Code (fun M s => P M s ↔ R M s) :=
  ((a.imp b).both (b.imp a)).changeTo fun _ _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
def every {B : ∀ M : Sets.{0}, Asn M → M.obj → Prop}
    (a : Code (fun M s => B M (fun i => s (i+1)) (s 0))) :
    Code (fun M s => ∀ t, B M s t) :=
  ⟨.all a.test,fun M s => forall_congr' fun t => a.correct M (push t s)⟩
def some {B : ∀ M : Sets.{0}, Asn M → M.obj → Prop}
    (a : Code (fun M s => B M (fun i => s (i+1)) (s 0))) :
    Code (fun M s => ∃ t, B M s t) :=
  (every (B:=fun M s t => ¬B M s t) a.neg).neg.changeTo fun _ _ => by simp

/-- Capture-free embedding of pure membership formulas under an arbitrary
renumbering of the free indices. -/
def embed (r : Nat → Nat) (p : Formula) :
    Code (fun M s => p.holds M.mem (fun i => s (r i))) :=
  match p with
  | .eq i j => eq (.index (r i)) (.index (r j))
  | .mem i j => mem (.index (r i)) (.index (r j))
  | .bot => ⟨.bot,fun _ _ => Iff.rfl⟩
  | .imp p q => (embed r p).imp (embed r q)
  | .all p =>
    every (B:=fun M s t => p.holds M.mem (push t (fun i => s (r i))))
      ((embed (push 0 (fun i => r i + 1)) p).changeTo fun _ _ => by
        apply Iff.of_eq
        congr 1
        funext i
        cases i <;> rfl)

end Code

macro "quote1634" : tactic => `(tactic|
  repeat first | apply Code.mem | apply Code.eq | apply Code.iff | apply Code.both
               | apply Code.either | apply Code.neg | apply Code.imp | apply Code.some
               | apply Code.every | apply Word.index | apply Word.empty | apply Word.omega
               | apply Word.omegaOne | apply Word.omegaTwo | apply Word.K | apply Word.pair
               | apply Word.app | apply Word.union | apply Word.power)

end IU1634.Syntax
