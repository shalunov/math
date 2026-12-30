import NeemanCube
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T f g a b p q S C : M.obj}

/-- The actual binary tests on the predecessor stock must lie in the
domain, for either atomic predicate. -/
def TestDomain (M : ZFCModel.{0}) (Q κ F : M.obj) :=
  ∀ f g D J, M.mem f Q → M.mem g Q → PartialFunctionOn M κ Q f D →
    PartialFunctionOn M κ Q g J → ∀ z S, ShortBinaryTest M f g S z → ∃ C, M.atPair F S C

def Entry (M : ZFCModel.{0}) (Q κ Λ E f a : M.obj) :=
  M.mem f Q ∧ M.mem a Λ ∧ ∃ D B, PartialFunctionOn M κ Q f D ∧ M.atPair E D B ∧ M.mem a B

theorem entry (t : Terms M Q κ Λ E T) (pt : M.mem p T) :
    ∃ f a, p = M.ordered f a ∧ Entry M Q κ Λ E f a := by
  obtain ⟨_,_,_,_,v,w,m,h,k,e⟩ := (t _).mp pt
  exact ⟨_,_,e,v,w,_,_,m,h,k⟩

theorem Entry.stock (t : Terms M Q κ Λ E T) (e : Entry M Q κ Λ E f a) :
    M.mem (M.ordered f a) T := by
  obtain ⟨u,v,_,_,w,x,y⟩ := e
  exact (t _).mpr ⟨_,_,_,_,u,v,w,x,y,rfl⟩

theorem Cell.imply {a : Row M} {p q : Row M → Prop} (d : Cell M H κ a p)
    (i : ∀ x, p x → q x) : Cell M H κ a q := by
  obtain ⟨_,_,u,v,w⟩ := d
  exact ⟨_,_,u,v,fun x h z => i _ (w x h z)⟩

def valueAt (M : ZFCModel.{0}) (f : M.obj) (i : Fin 3) (x : Row M) :=
  M.atPair f (x i) (M.app f (x i))

namespace Cube
variable (c : Cube M κ Λ E F H) {s : Row M} (w : Within M Λ s)
include c w

theorem valid (i : Fin 3) (h : Entry M Q κ Λ E f (s i)) :
    Cell M H κ s (valueAt M f i) := by
  obtain ⟨_,_,_,_,m,k,b⟩ := h
  exact (c.sign w (c.unary _ _ k i)).imply fun _ d => (m.2.map.2 _ (d.mp b)).2

theorem atomic (r : Rectangles M Q κ E F) (d : TestDomain M Q κ F)
    (i j : Fin 3) (h : Entry M Q κ Λ E f (s i)) (t : Entry M Q κ Λ E g (s j)) (z : Bool) :
    Cell M H κ s (fun x => ShortExtenderRead M F (M.ordered f (s i)) (M.ordered g (s j)) z ↔
      testAt M z (M.app f (x i)) (M.app g (x j))) := by
  obtain ⟨fq,_,D,_,m,_,_⟩ := id h
  obtain ⟨gq,_,J,_,n,_,_⟩ := id t
  obtain ⟨_,k⟩ := M.cartesian κ κ
  obtain ⟨S,_,u⟩ := actual_short_binary_test k m n z
  obtain ⟨C,b⟩ := d f g D J fq gq m n z S u
  have l : ShortExtenderRead M F (M.ordered f (s i)) (M.ordered g (s j)) z ↔
      M.atPair C (s i) (s j) := by
    constructor
    · rintro ⟨_,_,_,_,S',C',e,v,t',u',p⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) v
      have same : S' = S := M.laws.ext _ _ (fun y => (t' y).trans (u y).symm)
      subst S'
      exact r.single _ _ _ u' b ▸ p
    exact fun p => ⟨_,_,_,_,_,_,rfl,rfl,u,b,p⟩
  refine (c.meet w (c.sign w (c.binary _ _ b i j))
    (c.meet w (c.valid w i h) (c.valid w j t))).imply ?_
  rintro x ⟨read,v1,v2⟩
  refine (l.trans read).trans ?_
  change M.mem (M.ordered (x i) (x j)) S ↔ _
  rw [u]
  constructor
  · rintro ⟨_,_,_,_,p,q,e,v⟩
    obtain ⟨e1,e2⟩ := ordered_inj (M := M) e
    subst_vars
    rw [map_at m.2.map p,map_at n.2.map q]
    exact v
  exact fun a => ⟨_,_,_,_,v1,v2,rfl,a⟩

end Cube
end IU13B1.Neeman
