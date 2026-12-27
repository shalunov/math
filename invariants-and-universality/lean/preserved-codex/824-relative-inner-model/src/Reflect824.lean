import ScaleLimit824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

def reflects (M : Sets.{u}) (p X : M.obj) (f : Formula) :=
  ∀ v : Nat → M.obj, (∀ i, M.mem (v i) X) →
    (interp M (inside M p) v f ↔ interp M (fun x => M.mem x X) v f)

variable {p a X : M.obj} {f : Formula}
include h
theorem reflection (o : M.Ordinal a) (l : level M p a X) (r : adequate M p X f) :
    reflects M p X f := by
  induction f with
  | eq | mem | bot => exact fun _ _ => Iff.rfl
  | imp f g ih jh =>
    have z : adequate M p X f ∧ adequate M p X g := by
      constructor
      · intro v t n
        obtain ⟨s,u,m,q⟩ := r v t n
        exact ⟨s,u,m,q.1⟩
      · intro v t n
        obtain ⟨s,u,m,q⟩ := r v t n
        exact ⟨s,u,m,q.2⟩
    exact fun v t => imp_congr (ih z.1 _ t) (jh z.2 _ t)
  | all f ih =>
    have y : adequate M p X f := by
      intro v t n
      obtain ⟨s,u,m,q⟩ := r v t n
      exact ⟨s,u,m,q.1⟩
    intro v t
    have s' : ∀ x, M.mem x X → ∀ i, M.mem (push x v i) X := by
      intro x u i
      cases i
      · exact u
      · exact t _
    constructor
    · intro z x m
      exact (ih y _ (s' x m)).mp (z x ⟨_,_,o,l,m⟩)
    · intro z
      obtain ⟨s,u,d,q⟩ := r v t (width (.all f))
      apply (instance_iff h p (.all f) u d).mp
      apply Classical.byContradiction
      intro bad
      obtain ⟨x,w,m,⟨Z,b⟩,g⟩ := q.2 bad
      apply g
      exact (instance_iff h p f b.1 (v := push x v) (fun i e =>
        fits_push h d b i (Nat.lt_succ_of_lt e))).mpr ((ih y _ (s' x m)).mpr (z x m))

theorem reflection_above (p : M.obj) (f : Formula) (o : M.Ordinal a) :
    ∃ b X, M.Ordinal b ∧ M.mem a b ∧ level M p b X ∧ reflects M p X f := by
  obtain ⟨b,Y,r,m,l,e⟩ := adequate_exists h p f o
  exact ⟨b,Y,r,m,l,reflection h r l e⟩
end Brief824.Relative
