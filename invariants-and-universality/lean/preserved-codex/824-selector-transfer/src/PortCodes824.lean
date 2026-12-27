import ReadCodes824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

def switchboard (A B C D : Wire M) : Wire M := fun i j =>
  taggedRow h (zero h) (taggedRow h (zero h) A) i j ∨
  taggedRow h (zero h) (taggedRow h (two h) B) i j ∨
  taggedRow h (one h) (taggedRow h (two h) C) i j ∨
  taggedRow h (two h) (taggedRow h (two h) D) i j

variable {A B C D : Wire M}
theorem links (u : RelIn M A) (v : RelIn M B) (w : RelIn M C) (z : RelIn M D) :
    RelIn M (switchboard h A B C D) :=
  Indexed.union h (tag h _ (tag h _ u)) (Indexed.union h (tag h _ (tag h _ v))
    (Indexed.union h (tag h _ (tag h _ w)) (tag h _ (tag h _ z))))

theorem resolve (A B C D : Wire M) (i j : O M) :
    (switchboard h A B C D (port h (zero h) (zero h) i) j ↔ A i j) ∧
    (switchboard h A B C D (port h (zero h) (two h) i) j ↔ B i j) ∧
    (switchboard h A B C D (port h (one h) (two h) i) j ↔ C i j) ∧
    (switchboard h A B C D (port h (two h) (two h) i) j ↔ D i j) := by
  obtain ⟨z,o,_,_,t,_⟩ := numbers h
  simp only [switchboard,port,taggedRow_iff,true_and,z,o,t,Ne.symm z,Ne.symm o,Ne.symm t,
    false_and,false_or,or_false,iff_self,and_self]

variable {p q d l x y : M.obj}
theorem routed (u : link M p q A) (rx : real M x) (ry : real M y)
    (i k : O M) (b : ∀ j, B k j ↔ A i j) :
    requiresAt B (blank M) (fun j => eval M q x y j.val) k ↔ eval M p x y i.val := by
  constructor
  · intro e
    obtain ⟨j,g,_⟩ := u.2.1 i
    exact (u.2.2 x y rx ry _ _ g).mpr (e.1 _ ((b j).mpr g))
  · intro e
    exact ⟨fun j t => (u.2.2 x y rx ry _ _ ((b j).mp t)).mp e,fun _ => False.elim⟩

theorem wires {f : M.obj} (cp : code M p) (cq : represented M q f) (cd : code M d) :
    ∃ v, code M v ∧ ∀ x r, real M x → real M r → ∃ U,
      (∀ i : O M, Holds M U i ↔ eval M v x r i.val) ∧ readings h U p d x r (M.app f r) := by
  obtain ⟨a,ca,ea⟩ := x_code h
  obtain ⟨c,cc,ec⟩ := yy_code h cq.2.1
  obtain ⟨g,cg,eg⟩ := yy_code h cd
  obtain ⟨l,cl,al,pl⟩ := combine_codes h ca cp
  obtain ⟨m,cm,cm',gm⟩ := combine_codes h cc cg
  obtain ⟨n,cn,ln,mn⟩ := combine_codes h cl cm
  obtain ⟨A,u⟩ := follow_route h al ln
  obtain ⟨B,b⟩ := follow_route h pl ln
  obtain ⟨C,w⟩ := follow_route h cm' mn
  obtain ⟨D,z⟩ := follow_route h gm mn
  obtain ⟨v,cv,e⟩ := conjunction h cn (links h u.1 b.1 w.1 z.1) (blank_in h)
  refine ⟨v,cv,?_⟩
  intro x r rx rr
  obtain ⟨V,t,_⟩ := Circuit.semantics h cv rx rr
  obtain ⟨U,_,k⟩ := sectionIn h (two h) V
  have j : ∀ i : O M, Holds M U i ↔ eval M v x r i.val :=
    fun i => (k _).trans (emitted h cv rx rr t i).symm
  have y := fun i => (j i).trans (e x r rx rr i)
  have o := resolve h A B C D
  refine ⟨_,j,?_,?_,?_,?_⟩
  · exact fun i => (y _).trans ((routed u rx rr i _ (fun j => (o i j).1)).trans (ea _ _ rx rr _))
  · intro i
    exact (y _).trans ((routed w rx rr i _ (fun j => (o i j).2.2.1)).trans
      ((ec _ _ rx rr i).trans (cq.2.2 r _ rr i.property).symm))
  · exact (y _).trans (routed b rx rr (zero h) _ (fun j => (o _ j).2.1))
  · exact (y _).trans ((routed z rx rr (zero h) _ (fun j => (o _ j).2.2.2)).trans
      (eg _ _ rx rr (zero h)))
end Brief824.Game
