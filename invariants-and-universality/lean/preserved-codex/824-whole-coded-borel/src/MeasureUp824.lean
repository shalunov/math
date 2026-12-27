import XorOpen824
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

variable {N : Sets.{u}} (j : Inner M N) {k n U D J : M.obj}

theorem word_back (nk : nat M k) {t : N.obj} (e : N.Map t (j.i k) N.two) :
    ∃ s, M.Map s k M.two ∧ j.i s = t := by
  rw [← j.two] at e
  obtain ⟨s,rfl⟩ := j.finite_graph ((j.nat_iff _).mpr nk) e
  exact ⟨s,(j.map_iff ..).mp e,rfl⟩

theorem word_up {s : M.obj} (e : M.Map s k M.two) : N.Map (j.i s) (j.i k) N.two := by
  rw [← j.two]
  exact (j.map_iff ..).mpr e

theorem job_iff (s u v : M.obj) :
    job N (j.i J) (j.i s) (j.i u) (j.i v) ↔ job M J s u v := by
  unfold job
  rw [← j.ordered,j.at_pair]

theorem packs_up (nk : nat M k) (nn : nat M n) (a : packs M k n D J) :
    packs N (j.i k) (j.i n) (j.i D) (j.i J) := by
  constructor
  · intro s dsN u muN
    obtain ⟨s,ds,rfl⟩ := j.unpack dsN
    obtain ⟨u,mu,rfl⟩ := word_back j nk muN
    obtain ⟨v,mv,e⟩ := a.1 _ ds _ mu
    exact ⟨_,word_up j mv,(job_iff j ..).mpr e⟩
  · intro s t u w v dsN dtN muN mwN mvN e g
    obtain ⟨s,ds,rfl⟩ := j.unpack dsN
    obtain ⟨t,dt,rfl⟩ := j.unpack dtN
    obtain ⟨u,mu,rfl⟩ := word_back j nk muN
    obtain ⟨w,mw,rfl⟩ := word_back j nk mwN
    obtain ⟨v,mv,rfl⟩ := word_back j nn mvN
    obtain ⟨x,y⟩ := a.2 _ _ _ _ _ ds dt mu mw mv ((job_iff j ..).mp e) ((job_iff j ..).mp g)
    exact ⟨congrArg j.i x,congrArg j.i y⟩

theorem covered_back (nn : nat M n) {t : N.obj} (a : covered N (j.i U) (j.i n) t) :
    ∃ s, covered M U n s ∧ j.i s = t := by
  obtain ⟨mN,s,l,vN,w,nl,ms,b⟩ := a
  obtain ⟨t,m,rfl⟩ := word_back j nn mN
  obtain ⟨s,v,rfl⟩ := j.unpack vN
  obtain ⟨l,nl',rfl⟩ := j.nat_back nl
  rw [← j.succ,j.mem] at w
  rw [← j.two,j.map_iff] at ms
  refine ⟨t,⟨m,s,l,v,w,nl',ms,?_⟩,rfl⟩
  intro i il
  have e := b _ ((j.mem ..).mpr il)
  have it : M.mem i n := by
    rcases (j.inside.succ_iff ..).mp w with rfl|u
    · exact il
    · exact (j.inside.omega_ord.2.1 _ nn) _ u _ il
  rw [j.app m it,j.app ms il] at e
  exact j.inj e

theorem small_open_up (nk : nat M k) (b : smallOpen M U k) :
    smallOpen N (j.i U) (j.i k) := by
  intro n nnN
  obtain ⟨n,nn,rfl⟩ := j.nat_back nnN
  obtain ⟨D,d,J,a⟩ := b _ nn
  refine ⟨j.i D,?_,_,packs_up j nk nn a⟩
  intro t v
  obtain ⟨s,u,rfl⟩ := covered_back j nn v
  exact (j.mem ..).mpr (d _ u)
end Brief824.Degree
