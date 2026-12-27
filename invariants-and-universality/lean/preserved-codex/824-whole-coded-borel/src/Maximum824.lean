import TrimLoss824
import DomainGraph824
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

variable {a b g : M.obj}

def maximalName (Q V S W E p a b T f : M.obj) :=
  best h W E p a f ∧ namesReal M Q T f ∧
  (¬refutable h Q V S T W E p a) ∧
  (∀ d, code M d →
    (belowClass M (M.app V d) (M.app V a) ↔
      ∃ R, M.Map R M.omega Q ∧ ¬refutable h Q V S R W E p d)) ∧
  code M b ∧ (∀ r, real M r → (event M b r ↔ ¬event M a r)) ∧
  (∀ d, strengthens M d b → ∀ R g, namesReal M Q R g →
      refutable h Q V S R W E p d ∧ forcedPlay h Q V S W E p d g)

include h
theorem wins_below (m : best h W E p a f) (le : aeLe M (event M d) (event M a)) :
    coinNull M (fun r => ¬ selectedOn h W E p d f r) := by
  refine null_sub le ?_
  intro r rr n
  exact ⟨Classical.byContradiction (fun u => n fun t => False.elim (u t)),
    fun t => n fun _ => m.2.2.1 _ rr t⟩

theorem maximum_criterion (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (cl : classes M C Q V) (rn : randomName M Q S)
    (cp : code M p) (w : works M W) (m : best h W E p a f) (cd : code M d) :
    belowClass M (M.app V d) (M.app V a) ↔
      ∃ R, M.Map R M.omega Q ∧ ¬refutable h Q V S R W E p d := by
  rw [quotient_le h z cl cd m.1,existence_iff h z wo cl rn cp cd w]
  constructor
  · exact fun l => ⟨_,m.2.1,wins_below h m l⟩
  · rintro ⟨g,v,u⟩
    obtain ⟨c,ac,t⟩ := trim_losses h z w v cp cd u
    exact ae_trans h z t (m.2.2.2 _ ac)

/-- The Boolean region admitting a strategy name with no forced defeat has a largest
element. A single name realizes it. On the complementary region every
reading has a forced counterplay inside any given positive subcondition. -/
theorem maximum_name (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (cl : classes M C Q V) (rn : randomName M Q S)
    (cp : code M p) (w : works M W) (t : turns M E) :
    ∃ a b T f, maximalName h Q V S W E p a b T f := by
  obtain ⟨G,e⟩ := winning_graph h cp w t
  obtain ⟨a,f,m⟩ := best_on_graph h z wo (G:=G) e
  obtain ⟨T,y⟩ := name_of_read h z wo cl m.2.1
  obtain ⟨b,l,x⟩ := event_not h m.1
  have v := fun d cd => maximum_criterion h z wo cl rn cp w m (d:=d) cd
  have j := wins_below h m (d:=a) (ae_of h fun _ _ => id)
  refine ⟨a,b,T,f,m,y,(named_win_iff h z wo cl rn cp m.1 w y).mpr j,v,l,x,?_⟩
  intro d s R g u
  have o : refutable h Q V S R W E p d := by
    apply Classical.byContradiction
    intro n
    have k := (quotient_le h z cl s.1.1 m.1).mp ((v _ s.1.1).mpr ⟨R,u.1,n⟩)
    exact (decision h z m.1 l x).2.2.1 d ⟨s.1,k⟩ s
  exact ⟨o,named_failure h z wo cl rn cp s.1.1 w u
    ((refutation_iff h z wo cl rn cp s.1.1 w u).mp o)⟩
end Brief824.Degree
