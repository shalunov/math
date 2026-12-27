import Best824
import NullHull824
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

variable {a : M.obj}
include h
theorem lost_hull (z : choice M) (w : works M W) (mf : codedMap M f)
    (cp : code M p) (cd : code M d)
    (n : coinNull M (fun r => ¬ selectedOn h W E p d f r)) (s : Bool) :
    ∃ b, code M b ∧ coinNull M (event M b) ∧
      ∀ r, real M r → lossSet h W E p d f s r → event M b r := by
  obtain ⟨i,c⟩ := (codedMap_iff _).mp mf
  obtain ⟨j,g⟩ := failure_code h cp c cd w E s
  obtain ⟨q,cq,e⟩ := loss_code h g
  have v : coinNull M (fun r => ∃ x, real M x ∧ I M q x r) := by
    refine null_sub n ?_
    rintro r rr ⟨x,rx,y⟩
    exact (bad_parameter h w mf rr).mpr ⟨s,x,rx,(e _ _ rx rr).mp y⟩
  obtain ⟨b,m,t,u⟩ := null_hull h z cq v
  exact ⟨b,m,t,fun _ rr ⟨x,rx,y⟩ => u _ _ rr rx ((e _ _ rx rr).mpr y)⟩

theorem trim_losses (z : choice M) (w : works M W) (mf : codedMap M f)
    (cp : code M p) (cd : code M d)
    (n : coinNull M (fun r => ¬ selectedOn h W E p d f r)) :
    ∃ c, attainable h W E p c ∧ aeLe M (event M d) (event M c) := by
  obtain ⟨l,cl,nl,y⟩ := lost_hull h z w mf cp cd n true
  obtain ⟨b,cb,nb,x⟩ := lost_hull h z w mf cp cd n false
  obtain ⟨i,ci,v⟩ := event_not h cl
  obtain ⟨j,cj,u⟩ := event_not h cb
  obtain ⟨o,co,t⟩ := event_and h ci cj
  obtain ⟨q,cq,s⟩ := event_and h cd co
  refine ⟨q,⟨cq,f,mf,?_⟩,null_sub (null_union h z nl nb) ?_⟩
  · intro r rr a'
    obtain ⟨m,g⟩ := (s r rr).mp a'
    obtain ⟨a,b'⟩ := (t r rr).mp g
    apply Classical.byContradiction
    intro bad
    have j' : ¬selectedOn h W E p d f r := fun c => bad (c m)
    obtain ⟨side,d'⟩ := (bad_parameter h w mf rr).mp j'
    cases side
    · exact (u _ rr).mp b' (x _ rr d')
    · exact (v _ rr).mp a (y _ rr d')
  · rintro r rr ⟨m,n'⟩
    exact Classical.or_iff_not_imp_left.mpr fun a => Classical.byContradiction fun b' =>
      n' ((s r rr).mpr ⟨m,(t r rr).mpr ⟨(v _ rr).mpr a,(u _ rr).mpr b'⟩⟩)

theorem large_domain (z : choice M) (cq : code M q) (a' : absoluteness M p q)
    (g : ∀ x, real M x → ideal M p x) (v : ∀ r, real M r → cone M (fun x => I M q x r))
    (w : works M W) (t : turns M E) (b : best h W E q a f)
    (y : coinNull M (fun r => ¬event M a r)) : cone M (fun x => I M p x x) := by
  obtain ⟨d,_,l⟩ := full_event h
  have n : coinNull M (fun r => ¬selectedOn h W E q d f r) :=
    null_sub y fun r rr s e => s fun _ => b.2.2.1 r rr e
  obtain ⟨c,U,rc,u,k⟩ := moving_cone h z a' v w t b.2.1 l n _ (two h).property
  exact diagonal_finish h z cq a' g rc u (fun _ _ rr rx j => (k _ rr j).2 _ rx)
end Brief824.Degree
