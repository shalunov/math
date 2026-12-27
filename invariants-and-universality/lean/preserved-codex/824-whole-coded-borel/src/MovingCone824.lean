import LookupPair824
import RecodePlay824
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

open UnionCode
include h

theorem moving_cone (z : choice M) (a : absoluteness M p q)
    (v : ∀ r, real M r → cone M (fun x => I M q x r))
    (w : works M W) (t : turns M E) (mf : codedMap M f)
    (full : ∀ x, real M x → event M d x)
    (n : coinNull M (fun r => ¬ selectedOn h W E q d f r)) :
    ∀ k, nat M k → ∃ c U, real M c ∧ smallOpen M U k ∧
      ∀ r, real M r → ¬openCover M U r → onBit M (M.app f r) (zero h) ∧
        ∀ x, real M x → tle M c x → tle M r x → I M q x r := by
  obtain ⟨Y,m,u⟩ := recode_play h w t mf true
  obtain ⟨Z,l,g⟩ := recode_play h w t mf false
  intro k nk
  obtain ⟨c,L,rc,s,b⟩ := pair_lookup h z m l (h.succ_nat nk)
  have i : affordable M (M.succ k) (openCover M L) := ⟨_,s,fun _ _ => id⟩
  obtain ⟨U,j,e⟩ := affordable_union h z nk i (R:=fun r => ¬selectedOn h W E q d f r)
    (n _ (h.succ_nat nk))
  refine ⟨_,_,rc,j,?_⟩
  intro r rr o
  have y : selectedOn h W E q d f r := Classical.byContradiction fun d' => o (e _ rr (.inr d'))
  obtain ⟨side,S,r',st,dt,win⟩ := y (full _ rr)
  have z' := fun x rx => b x r rx rr (fun a' => o (e _ rr (.inl a')))
  have p' := signed_evaluation h a rr rc (v _ rr) win (by
    intro x rx cx tx
    obtain ⟨l',u'⟩ := z' x rx cx tx
    cases side
    · exact g _ _ rr rx u' _ st dt
    · exact u _ _ rr rx l' _ st dt)
  exact ⟨r'.mpr p'.1,p'.2⟩

theorem from_name (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (cl : classes M C Q V) (b : randomName M Q S)
    (cq : code M q) (a : absoluteness M p q)
    (g : ∀ x, real M x → ideal M p x)
    (v : ∀ r, real M r → cone M (fun x => I M q x r))
    (cd : code M d) (full : ∀ x, real M x → event M d x)
    (w : works M W) (t : turns M E)
    (m : M.Map T M.omega Q) (nr : ¬refutable h Q V S T W E q d) :
    cone M (fun x => I M p x x) := by
  obtain ⟨_,_,f,_,_,_,_,_,_,r,_⟩ := read_name h z wo cl m
  have n := (named_win_iff h z wo cl b cq cd w r).mp nr
  obtain ⟨c,U,rc,u,e⟩ := moving_cone h z a v w t r.2.1 full n _ (two h).property
  exact diagonal_finish h z cq a g rc u (fun _ _ rr rx j => (e _ rr j).2 _ rx)
end Brief824.Degree
