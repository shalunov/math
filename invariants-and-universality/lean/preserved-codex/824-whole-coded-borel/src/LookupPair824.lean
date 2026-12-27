import ConePlayCoded824
import Complete824
import IdealFinish824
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

include h
theorem pair_lookup (z : choice M) {f g k : M.obj} (mf : codedMap M f) (mg : codedMap M g)
    (nk : nat M k) : ∃ c U, real M c ∧ smallOpen M U k ∧
      ∀ x r, real M x → real M r → ¬openCover M U r → tle M c x → tle M r x →
        tle M (M.app f r) x ∧ tle M (M.app g r) x := by
  obtain ⟨a,L,ra,s,e⟩ := coded_lookup h z mf (h.succ_nat nk)
  obtain ⟨b,R,rb,t,u⟩ := coded_lookup h z mg (h.succ_nat nk)
  obtain ⟨c,rc,ca,cb⟩ := tle_upper h ra rb
  have l : affordable M (M.succ k) (openCover M L) := ⟨L,s,fun _ _ => id⟩
  have j : affordable M (M.succ k) (openCover M R) := ⟨R,t,fun _ _ => id⟩
  obtain ⟨U,v,w⟩ := affordable_union h z nk l j
  refine ⟨_,_,rc,v,?_⟩
  intro x r rx rr d cx y
  exact ⟨e _ _ rx rr (fun o => d (w _ rr (.inl o))) (tle_trans h ra rc rx ca cx) y,
    u _ _ rx rr (fun o => d (w _ rr (.inr o))) (tle_trans h rb rc rx cb cx) y⟩

theorem invariant_section (a : absoluteness M p q) {x y r : M.obj}
    (rx : real M x) (ry : real M y) (rr : real M r) (e : equivalent M x y) :
    I M q x r ↔ I M q y r :=
  (a (same h) rx rr).trans ((Iff.intro (across_equiv h rx ry e)
    (across_equiv h ry rx ⟨e.2,e.1⟩)).trans (a (same h) ry rr).symm)

theorem signed_evaluation (a : absoluteness M p q) {r c : M.obj}
    (rr : real M r) (rc : real M c) (v : cone M (fun x => I M q x r))
    {U : M.obj} {side : Bool} (w : wins M E q r U side)
    (e : ∀ x, real M x → tle M c x → tle M r x →
       ∃ y, real M y ∧ equivalent M x y ∧ obeys M E U y side) :
    side = true ∧ ∀ x, real M x → tle M c x → tle M r x → I M q x r := by
  have s (x) (rx : real M x) (u : tle M c x) (z : tle M r x) : I M q x r ↔ side = true := by
    obtain ⟨y,ry,g,b⟩ := e x rx u z
    exact (invariant_section h a rx ry rr g).trans (w _ ry b)
  obtain ⟨b,rb,u,t⟩ := tle_upper h rc rr
  obtain ⟨x,rx,m,l⟩ := cone_cofinal h v b rb
  have st := (s _ rx (tle_trans h rc rb rx u m) (tle_trans h rr rb rx t m)).mp l
  exact ⟨st,fun _ y o j => (s _ y o j).mpr st⟩

theorem full_event : ∃ d, code M d ∧ ∀ x, real M x → event M d x := by
  obtain ⟨q,c,e⟩ := as_event h (P:=fun _ => True)
    (disj h (left_code h) (complement h (left_code h)))
    (fun _ _ => iff_true_intro (Classical.em _))
  exact ⟨_,c,fun _ r => (e _ r).mpr trivial⟩
end Brief824.Degree
