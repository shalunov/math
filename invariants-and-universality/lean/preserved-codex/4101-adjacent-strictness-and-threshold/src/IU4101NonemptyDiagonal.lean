import IU4101InternalVirtualReadout
import IU4103Running
import IU4103Recipe
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4101InternalDiagonal
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def Live (A S : V) := sub S A ∧ ¬ void S

def Distinct (A : V) := ∃ x y : V, x ∈ A ∧ y ∈ A ∧ x ≠ y

def liveF (A S : Nat) : F := both (subF S A) (.imp (voidF S) .bot)

theorem liveS (s : Nat → V) (A S : Nat) : sat (liveF A S) s ↔ Live (s A) (s S) := by
  simp only [liveF,Live,andS,subS,voidS,sat]

def distinctF (A : Nat) : F :=
  ex (ex (both (.mem 1 (A+2)) (both (.mem 0 (A+2)) (.imp (.eq 1 0) .bot))))

theorem distinctS (s : Nat → V) (A : Nat) : sat (distinctF A) s ↔ Distinct (s A) := by
  simp only [distinctF,Distinct,exS,andS,sat,push,Ne]

/-- A separating relation is already impossible. No selection of an output
from each set of possible values is used, even in the internal universe. -/
theorem no_live_relation (H : ZF V) {A R : V} (twoA : Distinct A)
    (reach : ∀ S : V, Live A S → ∃ x : V, x ∈ A ∧ val R S x)
    (separates : ∀ S T x : V, Live A S → Live A T → val R S x → val R T x → S = T) :
    False := by
  obtain ⟨D,hd⟩ := sep H A
    (fun x => ¬ ∃ S : V, Live A S ∧ val R S x ∧ x ∈ S)
    (.imp (ex (both (liveF 2 0) (both (valF 3 0 1) (.mem 1 0)))) .bot)
    (push A fun _ => R)
    (by intros; simp only [exS,andS,liveS,valS,sat,push])
  have ds : sub D A := fun x h => ((hd x).mp h).1
  have empty : void D := by
    intro d hd'
    have ld : Live A D := ⟨ds,fun h => h d hd'⟩
    obtain ⟨x,xa,dx⟩ := reach D ld
    have nx : x ∉ D := fun hx => ((hd x).mp hx).2 ⟨D,ld,dx,hx⟩
    apply nx
    refine (hd x).mpr ⟨xa,?_⟩
    rintro ⟨S,ls,sx,xs⟩
    exact nx (separates S D x ls ld sx dx ▸ xs)
  have self (S x : V) (ls : Live A S) (xa : x ∈ A) (sx : val R S x) : x ∈ S := by
    apply Classical.byContradiction
    intro n
    apply empty x
    refine (hd x).mpr ⟨xa,?_⟩
    rintro ⟨T,lt,tx,xt⟩
    exact n (separates T S x lt ls tx sx ▸ xt)
  obtain ⟨u,v,ua,va,ne⟩ := twoA
  have la : Live A A := ⟨fun _ h => h,fun h => h u ua⟩
  obtain ⟨x,xa,ax⟩ := reach A la
  obtain ⟨S,hS⟩ := H.2.2.2.1 x x
  have one (y : V) (ys : y ∈ S) : y = x := ((hS y).mp ys).elim id id
  have ls : Live A S := ⟨fun y ys => (one y ys).symm ▸ xa,
    fun h => h x ((hS x).mpr (.inl rfl))⟩
  obtain ⟨y,ya,sy⟩ := reach S ls
  have yx := one y (self S y ls ya sy)
  subst y
  have e := separates A S x la ls ax sy
  exact ne ((one u (e ▸ ua)).trans (one v (e ▸ va)).symm)

#print axioms no_live_relation
end IU4101InternalDiagonal
