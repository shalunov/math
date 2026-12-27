import ConePlayFixed824
import XorCompute824
import SelectorUp824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {C Q V S T p f W E d q : M.obj}

open Run
variable {r x y U : M.obj}
include h

theorem diagonal_code (cq : code M q) :
    ∃ d, code M d ∧ ∀ x r, real M x → real M r → (I M d x r ↔ I M q x x) := by
  let X : Output M := fun c _ => c.x
  have rx : produces X := fun c _ => c.rx
  have e : encoded h X := repeated h (left_code h)
  obtain ⟨d,b,u⟩ := export_code h (substitute h rx rx e e (membership h cq))
  exact ⟨d,b,fun x r a t => u ⟨M,same h,x,r,a,t⟩ (zero h)⟩

omit h in
theorem across_down (g : ∀ y, real M y → ideal M p y)
    (rx : real M x) (ry : real M y) (t : tle M x y) {a : M.obj}
    (b : across M p a y) : across M p a x :=
  fun u ru e => (g _ ru).2.1 _ _ rx ry t (b u ru e)

theorem diagonal_move (g : ∀ y, real M y → ideal M p y)
    (rx : real M x) (ry : real M y) (t : equivalent M x y)
    (a : across M p x x) : across M p y y :=
  across_equiv h rx ry t (across_down g ry rx t.2 a)

theorem diagonal_cone_of_cofinal (z : choice M) (cq : code M q) (a : absoluteness M p q)
    (g : ∀ y, real M y → ideal M p y) (m : cofinalReal M (fun x => across M p x x)) :
    cone M (fun x => across M p x x) := by
  obtain ⟨d,c,u⟩ := diagonal_code h cq
  obtain ⟨side,b,rb,f'⟩ := fixed_signed z h c cq.1
  have f (x) (rx : real M x) (k : tle M b x) : across M p x x ↔ side = true := by
    obtain ⟨y,ry,s,v⟩ := f' x rx k
    exact (Iff.intro (diagonal_move h g rx ry s) (diagonal_move h g ry rx ⟨s.2,s.1⟩)).trans
      ((a (same h) ry ry).symm.trans ((u y _ ry cq.1).symm.trans v))
  obtain ⟨x,rx,t,e⟩ := m b rb
  exact ⟨b,rb,fun y ry s => (f y ry s).mpr ((f x rx t).mp e)⟩

theorem paired_quarter (rz : real M r) (a : smallOpen M U M.two) :
    ∃ x y, real M x ∧ real M y ∧ xorAt M r M.omega x y ∧
      ¬openCover M U x ∧ ¬openCover M U y := by
  obtain ⟨V,v⟩ := xor_family h rz U
  obtain ⟨x,rx,t⟩ := half_avoided h (xor_pair_small h rz (one h).property v a)
  obtain ⟨y,ry,e⟩ := xor_real h rz rx
  refine ⟨x,y,rx,ry,e,?_,?_⟩
  · rintro ⟨s,l,m,c⟩
    exact t ⟨s,l,(cup_ok h ..).mpr (.inr m),c⟩
  · intro b
    obtain ⟨s,l,m,c⟩ := xor_open h v rx e b
    exact t ⟨s,l,(cup_ok h ..).mpr (.inl m),c⟩

omit h in
theorem xor_flip {z : M.obj} (e : xorAt M z M.omega x y) : xorAt M y M.omega x z := by
  intro i ni
  rw [e _ ni]
  grind

theorem xor_bounds {z B D : M.obj} (d : affine M true D) (w : weave M D x y B)
    (rz : real M z) (e : xorAt M z M.omega x y) :
    tle M z B ∧ tle M x B ∧ tle M y B :=
  ⟨xor_compute h d w rz (xor_flip e),weave_projections h d w⟩
end Brief824.Degree
