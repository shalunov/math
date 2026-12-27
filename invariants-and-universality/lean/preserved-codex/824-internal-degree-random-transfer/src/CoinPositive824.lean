import CoinLimit824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
include h
theorem half_avoided {U : M.obj} (b : smallOpen M U M.one) :
    ∃ x, real M x ∧ ¬openCover M U x := by
  obtain ⟨X,a⟩ := tree_set h U
  obtain ⟨F,m,g⟩ := tree_branch h a b
  obtain ⟨x,r,v⟩ := branch_limit h a m g
  refine ⟨x,r,?_⟩
  rintro ⟨s,l,u,nl,w,d⟩
  obtain ⟨y,c⟩ := branch_high h a m g _ nl
  have sl := h.succ_nat nl
  obtain ⟨⟨n,nn,t⟩,e⟩ := (a _).mp (m.2 _ sl).1
  obtain ⟨k,p,nk,lk,j,o,z⟩ := e _ nl
  have ln := (h.fmap t c).1
  apply z
  refine ⟨j,s,l,u,(h.succ_iff ..).mpr (.inr lk),nl,w,?_⟩
  intro i il
  have q := (t.2 i (Address.lt_trans h nn il ln)).2
  exact (h.fmap j (o _ q)).2.trans (((h.fmap r (v _ sl _ q)).2).symm.trans (d _ il))

theorem total_positive : positive M (fun _ => True) := by
  intro e
  obtain ⟨U,b,t⟩ := e _ (one h).property
  obtain ⟨x,r,v⟩ := half_avoided h b
  exact v (t _ r trivial)

theorem nontrivial {C Q V : M.obj} (z : choice M) (t : classes M C Q V) :
    ∃ p q, condition M p ∧ code M q ∧ (∀ x, real M x → event M p x ∧ ¬event M q x) ∧
      M.app V p ≠ M.app V q := by
  obtain ⟨q,b,e⟩ := bottom h
  obtain ⟨p,c,y⟩ := event_not h b
  have f (x) (rx : real M x) := (y _ rx).mpr (e _ rx)
  have pos : positive M (event M p) :=
    fun n => total_positive h (null_sub n fun _ rx _ => f _ rx)
  refine ⟨p,q,⟨c,pos⟩,b,fun x rx => ⟨f x rx,e x rx⟩,?_⟩
  intro eq
  exact pos (null_sub ((quotient_eq h z t c b).mp eq).1 fun _ rx a => ⟨a,e _ rx⟩)
end Brief824.Degree
