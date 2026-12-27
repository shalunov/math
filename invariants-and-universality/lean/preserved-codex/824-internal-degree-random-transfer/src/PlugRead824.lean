import Plug824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

def inputs (c : Context M) {x y : c.B.obj} (a : real c.B x) (b : real c.B y) : Context M :=
  ⟨c.B,c.j,x,y,a,b⟩

variable {A L : Lists M} {c : Context M} {U V : c.B.obj}
theorem plug_layer (r : reads (plug h A L) c U)
    (o : valAt c V = fun i => valAt c U (pair h (zero h) i)) (a : O M) (i : O M) :
    valAt c U (pair h (one h) (pair h a i)) ↔
      any L.X (fun k => output A (valAt c V) (pair h (zero h) (pair h a k))) i ∨
      any L.Y (fun k => output A (valAt c V) (pair h (one h) (pair h a k))) i ∨
      any L.pos (fun k => valAt c U (pair h (one h) (pair h a k))) i ∨
      any L.neg (fun k => ¬valAt c U (pair h (one h) (pair h a k))) i := by
  rw [o,r.2]
  simp only [plug]
  unfold Game.edges2
  simp only [any_union,any_row,any_tile,Ne.symm (numbers h).1,false_and,true_and,
    false_or,any_feed,any_copy]
  change (_ ∨ _) ↔ any L.X _ i ∨ any L.Y _ i ∨ any L.pos _ i ∨ any L.neg _ i
  unfold output
  unfold any
  grind

theorem plug_value (r : reads (plug h A L) c U)
    (o : valAt c V = fun i => valAt c U (pair h (zero h) i)) (a : O M)
    {x y : c.B.obj} (rx : real c.B x) (ry : real c.B y)
    (bx : ∀ k, output A (valAt c V) (pair h (zero h) (pair h a k)) ↔ onBit c.B x (num c k))
    (by' : ∀ k, output A (valAt c V) (pair h (one h) (pair h a k)) ↔ onBit c.B y (num c k)) :
    ∃ T : c.B.obj, reads L (inputs c rx ry) T ∧ ∀ i,
      (output (plug h A L) (valAt c U) (pair h a i) ↔ output L (valAt c T) i) := by
  obtain ⟨S,_,s⟩ := partition h c U (one h)
  obtain ⟨T,t,q⟩ := partition h c S a
  rw [s] at q
  have read : reads L (inputs c rx ry) T := by
    refine ⟨t,?_⟩
    change ∀ i, valAt c T i ↔ any L.X (fun k => onBit c.B x (num c k)) i ∨
      any L.Y (fun k => onBit c.B y (num c k)) i ∨ any L.pos (valAt c T) i ∨
      any L.neg (fun k => ¬valAt c T k) i
    rw [q]
    intro i
    exact (plug_layer h r o a i).trans (by simp only [bx,by'])
  refine ⟨T,read,?_⟩
  intro i
  change any (plug h A L).out _ _ ↔ any L.out _ i
  rw [q]
  simp only [plug,any_comp,any_copy]
  exact exists_congr fun _ => and_congr Iff.rfl (any_channel h ..)

variable {F G H S : Family M}
theorem replace_inputs (s : coded S) (f : coded F) (g : coded G)
    (t : ∀ (c : Context M) (a : O M), ∃ (x y : c.B.obj) (rx : real c.B x) (ry : real c.B y),
      (∀ k, F c (pair h a k) ↔ onBit c.B x (num c k)) ∧
      (∀ k, G c (pair h a k) ↔ onBit c.B y (num c k)) ∧
      ∀ i, (S (inputs c rx ry) i ↔ H c (pair h a i))) : coded H := by
  obtain ⟨P,⟨A,d,v,j⟩,b,e⟩ := paired h f g
  obtain ⟨L,l,w,u⟩ := s
  refine ⟨_,plug_stored h d l,plug_valid h v w,?_⟩
  intro c U r k
  obtain ⟨a,i,rfl⟩ := decompose h k
  obtain ⟨V,n,o⟩ := plug_base h r
  obtain ⟨x,y,rx,ry,bx,by',z⟩ := t c a
  obtain ⟨T,m,q⟩ := plug_value h r o a rx ry
    (fun k => (j c V n _).trans ((b c _).trans (bx k)))
    (fun k => (j c V n _).trans ((e c _).trans (by' k)))
  exact (q i).trans ((u (inputs c rx ry) T m i).trans (z i))
end Brief824.Degree
