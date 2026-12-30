import NeemanBounds
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4800000
open IU16410 IU16410.ZFCModel
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {κ Λ E F H S C U V : M.obj}

/-- Three fixed argument slots. The actual extender key is the
left-associated ordered triple in M, following Neeman p. 9. -/
abbrev Row (M : ZFCModel.{0}) := Fin 3 → M.obj
def Within (M : ZFCModel.{0}) (κ : M.obj) (x : Row M) := ∀ i, M.mem (x i) κ
def Hit (M : ZFCModel.{0}) (S : M.obj) (x : Row M) :=
  M.mem (M.ordered (M.ordered (x 0) (x 1)) (x 2)) S

def Lift3 (M : ZFCModel.{0}) (κ Λ H : M.obj) (p q : Row M → Prop) :=
  ∃ S C, M.atPair H S C ∧ (∀ x, Within M κ x → (Hit M S x ↔ p x)) ∧
    (∀ x, Within M Λ x → (Hit M C x ↔ q x))

/-- The arity-three fragment of the Boolean, permutation and product
laws for the actual decoded tables. It mentions no representatives. -/
structure Cube (M : ZFCModel.{0}) (κ Λ E F H : M.obj) : Prop where
  empty : ∀ S C, M.atPair H S C → (∀ x, Within M κ x → ¬ Hit M S x) →
    ∀ x, Within M Λ x → ¬ Hit M C x
  compl : ∀ S C, M.atPair H S C →
    Lift3 M κ Λ H (fun x => ¬ Hit M S x) (fun x => ¬ Hit M C x)
  inter : ∀ S C U V, M.atPair H S C → M.atPair H U V →
    Lift3 M κ Λ H (fun x => Hit M S x ∧ Hit M U x) (fun x => Hit M C x ∧ Hit M V x)
  unary : ∀ S C, M.atPair E S C → ∀ i : Fin 3,
    Lift3 M κ Λ H (fun x => M.mem (x i) S) (fun x => M.mem (x i) C)
  binary : ∀ S C, M.atPair F S C → ∀ i j : Fin 3,
    Lift3 M κ Λ H (fun x => M.atPair S (x i) (x j)) (fun x => M.atPair C (x i) (x j))

def Cell (M : ZFCModel.{0}) (H κ : M.obj) (a : Row M) (p : Row M → Prop) :=
  ∃ S C, M.atPair H S C ∧ Hit M C a ∧ ∀ x, Within M κ x → Hit M S x → p x

namespace Cube
variable (c : Cube M κ Λ E F H) {a : Row M} {p q : Row M → Prop}
include c

theorem realize (d : Cell M H κ a p) (w : Within M Λ a) :
    ∃ x, Within M κ x ∧ p x := by
  obtain ⟨S,C,t,h,b⟩ := d
  by_contra no
  exact c.empty _ _ t (fun x k e => no ⟨x,k,b _ k e⟩) _ w h

theorem meet (w : Within M Λ a) (d : Cell M H κ a p) (e : Cell M H κ a q) :
    Cell M H κ a (fun x => p x ∧ q x) := by
  obtain ⟨S,C,t,u,v⟩ := d
  obtain ⟨U,V,f,g,i⟩ := e
  obtain ⟨_,_,l,m,n⟩ := c.inter _ _ _ _ t f
  refine ⟨_,_,l,(n _ w).mpr ⟨u,g⟩,fun x k h =>
    ⟨v _ k ((m x k).mp h).1,i _ k ((m x k).mp h).2⟩⟩

theorem sign (w : Within M Λ a) (s : Lift3 M κ Λ H p q) :
    Cell M H κ a (fun x => (q a ↔ p x)) := by
  obtain ⟨S,C,t,l,r⟩ := s
  by_cases b : q a
  · exact ⟨S,C,t,(r _ w).mpr b,fun x h u => ⟨fun _ => (l x h).mp u,fun _ => b⟩⟩
  obtain ⟨_,_,u,v,z⟩ := c.compl _ _ t
  exact ⟨_,_,u,(z _ w).mpr (fun y => b ((r _ w).mp y)),fun x h f =>
    ⟨fun y => (b y).elim,fun j => ((v x h).mp f ((l x h).mpr j)).elim⟩⟩

end Cube
end IU13B1.Neeman
