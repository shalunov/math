import Diagonal824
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
variable {c U : M.obj}
include h

/-- One common piece with exceptional mass at most one quarter suffices.
The central real is chosen above both the requested base and the table code. -/
theorem diagonal_cofinal (g : ∀ x, real M x → ideal M p x)
    (rc : real M c) (u : smallOpen M U M.two)
    (v : ∀ r x, real M r → real M x → ¬ openCover M U r → tle M c x → tle M r x →
      across M p x r) :
    cofinalReal M (fun x => across M p x x) := by
  intro b rb
  obtain ⟨z,rz,bz,cz⟩ := tle_upper h rb rc
  obtain ⟨r,s,rr,rs,e,t,l⟩ := paired_quarter h rz u
  obtain ⟨D,d⟩ := affine_exists h true
  obtain ⟨x,w⟩ := weave_exists h d rr rs
  obtain ⟨a,k,m⟩ := xor_bounds h d w rz e
  have f := tle_trans h rc rz w.1 cz a
  exact ⟨_,w.1,tle_trans h rb rz w.1 bz a,
    (across_weave h d w rr rs g).mpr ⟨v _ _ rr w.1 t f k,v _ _ rs w.1 l f m⟩⟩

theorem diagonal_finish (z : choice M) (cq : code M q) (a : absoluteness M p q)
    (g : ∀ x, real M x → ideal M p x) (rc : real M c) (u : smallOpen M U M.two)
    (v : ∀ r x, real M r → real M x → ¬ openCover M U r → tle M c x → tle M r x →
      I M q x r) :
    cone M (fun x => I M p x x) := by
  have j := diagonal_cofinal h g rc u
    (fun _ _ rr rx b t l => (a (same h) rx rr).mp (v _ _ rr rx b t l))
  obtain ⟨c',t,l⟩ := diagonal_cone_of_cofinal h z cq a g j
  exact ⟨c',t,fun _ rx k => across_self h rx (l _ rx k)⟩

theorem principal_ideal (m : represented M p f) (g : principal M p q) :
    ∀ x, real M x → ideal M q x := by
  intro x rx
  have r := ZF.real_image m rx
  have e := g (same h) m x
  refine ⟨⟨_,r,(e _ rx r).mpr (tle_refl h r)⟩,?_,?_⟩
  · intro a b ra rb t w
    exact (e _ rx ra).mpr (tle_trans h ra rb r t ((e _ rx rb).mp w))
  intro a b ra rb l k
  exact ⟨_,r,(e _ rx r).mpr (tle_refl h r),(e _ rx ra).mp l,(e _ rx rb).mp k⟩

/-- The function clause follows by constructing its principal ideal test
in the very same membership structure. -/
theorem function_of_ideals
    (v : ∀ p, code M p → (∀ x, real M x → ideal M p x) →
      (∀ r, real M r → cone M (fun x => I M p x r)) → cone M (fun x => I M p x x))
    (m : codedMap M f) (a : ∀ r, real M r → cone M (fun x => tle M r (M.app f x))) :
    cone M (fun x => tle M x (M.app f x)) := by
  obtain ⟨p,m⟩ := (codedMap_iff _).mp m
  obtain ⟨q,cq,g⟩ := principal_absolute h m.2.1
  have e := g (same h) m
  have b (r) (rr : real M r) : cone M (fun x => I M q x r) := by
    obtain ⟨t,rt,s⟩ := a _ rr
    exact ⟨t,rt,fun _ rx k => (e _ _ rx rr).mpr (s _ rx k)⟩
  obtain ⟨t,rt,s⟩ := v q cq (principal_ideal h m g) b
  exact ⟨t,rt,fun _ rx k => (e _ _ rx rx).mp (s _ rx k)⟩
end Brief824.Degree
