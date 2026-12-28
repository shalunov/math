import FragClosure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open IU11121.Hull

def At (V : ZFCModel.{0}) (t : V.obj) : Nat → V.obj → Prop
  | 0, x => ∃ s, t = V.ordered x s
  | i+1, x => ∃ y s, t = V.ordered y s ∧ At V s i x

theorem at_def (V : ZFCModel.{0}) (n t x : Nat) : V.D (fun e => At V (e t) n (e x)) := by
  induction n generalizing t x with
  | zero => exact D.some (D.orderedEq V (t+1) (x+1) 0)
  | succ n ih =>
    simp only [At]
    apply D.some
    apply D.some
    exact (D.orderedEq V (t+2) 1 0).both (ih 0 (x+2))

theorem at_zero : At V (V.ordered x y) 0 z ↔ x = z :=
  ⟨fun ⟨_,e⟩ => (ordered_inj (M := V) e).1,fun e => ⟨_,by rw [e]⟩⟩

theorem at_next (i : Nat) : At V (V.ordered x y) (i+1) z ↔ At V y i z := by
  constructor
  · rintro ⟨u,s,k,j⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) k
    exact j
  exact fun h => ⟨x,y,rfl,h⟩

def Binds (V : ZFCModel.{0}) (n : Nat) (t : V.obj) (s : Nat → V.obj) :=
  ∀ i, i < n → ∀ x, At V t i x ↔ s i = x

def Tuples (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ x y, V.mem x A → V.mem y A → V.mem (V.ordered x y) A

theorem pushed {t : V.obj} {s : Nat → V.obj} {n : Nat} (b : Binds V n t s) (x : V.obj) :
    Binds V n (V.ordered x t) (push x s) := by
  rintro (_|i) hi y
  · exact at_zero
  exact (at_next i).trans (b i (Nat.lt_of_succ_lt hi) y)

theorem tuple (u : Tuples V A) (n : Nat) (s : Nat → V.obj) (h : ∀ i, V.mem (s i) A) :
    ∃ t, V.mem t A ∧ Binds V n t s := by
  induction n generalizing s with
  | zero => exact ⟨_,h 0,fun _ b => (Nat.not_lt_zero _ b).elim⟩
  | succ n ih =>
    obtain ⟨t,ht,d⟩ := ih (fun i => s (i+1)) (fun i => h (i+1))
    refine ⟨_,u _ _ (h 0) ht,?_⟩
    rintro (_|i) hi y
    · exact at_zero
    exact (at_next i).trans (d i (Nat.lt_of_succ_lt_succ hi) y)

end IU13B2.Dyadic.Fragment
