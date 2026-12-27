import Raise824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Layer
open Indexed Approx Bad
universe u v
variable {N : Sets.{u}} {M : Sets.{v}} (j : Inner N M)
variable {D F : System N} {T P B : Wire N} {T' P' B' : Wire M}

def agrees (A : Wire N) (A' : Wire M) :=
  ∀ i k, A' (up j i) (up j k) ↔ A i k

theorem lift_layers (l : layers j.inside D F T P B)
    (t : agrees j T T') (p : agrees j P P') (b : agrees j B B') :
    layers j.outside (lift j D) (lift j F) T' P' B' := by
  obtain ⟨z,o,w⟩ := starts j
  have c : three j.outside = up j (three j.inside) := by
    exact Subtype.ext (show M.succ M.two = j.i (N.succ N.two) by rw [j.succ,j.two])
  have m : ∀ A x, Holds M (j.i A) (up j x) ↔ Holds N A x := fun _ _ => j.mem .. 
  have r : ∀ A x y, Arc M (j.i A) (up j x) (up j y) ↔ Arc N A x y := fun _ _ _ => j.at_pair ..
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a i
    obtain ⟨a,rfl⟩ := onto j a
    obtain ⟨i,rfl⟩ := onto j i
    simp only [lift,address,m,z,o,w,c,same_number,l.1]
  · intro a i d k
    obtain ⟨a,rfl⟩ := onto j a
    obtain ⟨i,rfl⟩ := onto j i
    obtain ⟨d,rfl⟩ := onto j d
    obtain ⟨k,rfl⟩ := onto j k
    simp only [lift,address,r,z,o,w,c,same_number,l.2.1,p i k,b i k,t i k]
  · intro a i d k
    obtain ⟨a,rfl⟩ := onto j a
    obtain ⟨i,rfl⟩ := onto j i
    obtain ⟨d,rfl⟩ := onto j d
    obtain ⟨k,rfl⟩ := onto j k
    simp only [lift,address,r,z,same_number,l.2.2.1]
  · intro a i
    obtain ⟨a,rfl⟩ := onto j a
    obtain ⟨i,rfl⟩ := onto j i
    simp only [lift,address,m,z,same_number,l.2.2.2.1]
  · intro a i
    obtain ⟨a,rfl⟩ := onto j a
    obtain ⟨i,rfl⟩ := onto j i
    simp only [lift,address,m,z,c,same_number,l.2.2.2.2]

theorem rel_up (p : RelIn N P) (e : agrees j P P') : RelIn M P' := by
  obtain ⟨A,a⟩ := p
  refine ⟨j.i A,?_⟩
  intro x y
  obtain ⟨i,rfl⟩ := onto j x
  obtain ⟨k,rfl⟩ := onto j y
  exact (j.at_pair A i.val k.val).trans ((a i k).trans (e i k).symm)

theorem projection (D : System N) (t : RelIn N T) (p : RelIn N P) (b : RelIn N B)
    (ta : agrees j T T') (pa : agrees j P P') (ba : agrees j B B') :
    ∃ q, real N q ∧
      ((∃ x, Tree.projection N q x) ↔ ∃ V, sat D V ∧ cover T P B (Holds N V)) ∧
      ((∃ x, Tree.projection M (j.i q) x) ↔
        ∃ V, sat (lift j D) V ∧ cover T' P' B' (Holds M V)) ∧
      certificate j (¬ ∃ V, sat D V ∧ cover T P B (Holds N V)) q := by
  obtain ⟨F,l⟩ := build j.inside D t p b
  obtain ⟨q,rq,f,g,k⟩ := project_both j F
  have e := sat_iff j.inside l p b
  have u := sat_iff j.outside (lift_layers j l ta pa ba) (rel_up j p pa) (rel_up j b ba)
  exact ⟨q,rq,f.trans e,g.trans u,fun n => k (fun s => n (e.mp s))⟩
end Brief824.Layer
