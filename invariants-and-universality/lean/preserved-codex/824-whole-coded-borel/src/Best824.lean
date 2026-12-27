import DomainRows824
import PasteFirst824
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

variable {a r G : M.obj}
def best (W E p a f : M.obj) :=
  code M a ∧ codedMap M f ∧ chooses h W E p a f ∧
    ∀ d, attainable h W E p d → aeLe M (event M d) (event M a)

def forcedPlay (Q V S W E p d f : M.obj) :=
  ∃ (side : Bool) (q u g R : M.obj), code M q ∧
      (∀ x r, real M x → real M r → (I M q x r ↔ defeat h W E p d x r (M.app f r) side)) ∧
      condition M u ∧ codedMap M g ∧ namesReal M Q R g ∧
      (∀ r, real M r → event M u r → defeat h W E p d (M.app g r) r (M.app f r) side) ∧
      forcesTest h Q V q R S u

include h
theorem best_on_graph (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (e : winningGraph h W E p G) : ∃ a f, best h W E p a f := by
  obtain ⟨D,d,b,o⟩ := attainable_sets h e
  obtain ⟨A,a,x,j,c,r,u,_⟩ := event_family_sup h z wo b (fun _ m => ((o _).mp m).1)
  obtain ⟨B,l,v⟩ := winning_rows h wo e x (fun _ ni => (o _).mp (j _ ni))
  obtain ⟨f,m,k⟩ := paste_first h x l
  refine ⟨a,f,c,m,?_,fun i w => u _ ((o _).mpr w)⟩
  intro y ry t
  obtain ⟨i,ni,a',t'⟩ := first_row h x ry ((r _ ry).mp t)
  obtain ⟨g,hg⟩ := h.read_function (l.2 _ ni)
  have eq := h.bit_ext (Word.image m.1 ry) (ZF.real_image hg ry)
    (fun n nn => (k _ ni _ ry a' t' n nn).trans (hg.2.2 _ _ ry nn).symm)
  rw [eq]
  exact v _ ni g hg y ry a'

theorem wins_fixed_names (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (cl : classes M C Q V) (cp : code M p) (rr : real M r) (t : turns M E) (W : M.obj) :
    ∃ (side : Bool) (U s T f : M.obj), strategy M U ∧ wins M E p r U side ∧
      real M s ∧ (UnionCode.onBit M s (zero h) ↔ side = true) ∧ describes h W s U ∧
      namesReal M Q T f ∧ ∀ y, real M y → M.app f y = s := by
  obtain ⟨side,U,s,m,b,a,e,l⟩ := pointwise h z cp rr t W
  obtain ⟨T,f,d,g⟩ := constant_name h z wo cl a
  exact ⟨_,_,_,_,_,m,b,a,e,l,d,g⟩
end Brief824.Degree
