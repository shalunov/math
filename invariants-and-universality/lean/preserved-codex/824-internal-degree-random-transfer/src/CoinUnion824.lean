import CoinPacking824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {k n A B f J : M.obj}
include h

theorem merged (nk : nat M k) (nn : nat M n)
    (m : M.Map f A B) (i : M.InjOn f A) (p : packs M (M.succ k) n B J) :
    ∃ K, packs M k n (cup M A B) K := by
  obtain ⟨K,q⟩ := booking h B J f (cup M A B)
  refine ⟨K,?_,?_⟩
  · intro s a u t
    obtain ⟨y,b,c,l,e⟩ : ∃ y b, M.mem y B ∧ M.mem b M.two ∧ tagIn M f s b y := by
      rcases (cup_ok h ..).mp a with g|g
      · exact ⟨_,M.one,(m.2 _ g).1,(h.succ_iff ..).mpr (.inl rfl),.inr ⟨rfl,(m.2 _ g).2⟩⟩
      · exact ⟨s,M.empty,g,h.zero_le (one h).property,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨w,j⟩ := push_env h ⟨k,nk,t⟩ l
    obtain ⟨v,r,d⟩ := p.1 y c w (cons_length h nk t j)
    exact ⟨v,r,(q _ _ _ a ⟨k,nk,t⟩ ⟨n,nn,r⟩).mpr ⟨y,b,w,c,e,j,d⟩⟩
  · intro s t u w v a b l r e d g
    obtain ⟨x,c,z,mx,y,j,o⟩ := (q _ _ _ a ⟨k,nk,l⟩ ⟨n,nn,e⟩).mp d
    obtain ⟨x',c',z',mx',y',j',o'⟩ := (q _ _ _ b ⟨k,nk,r⟩ ⟨n,nn,e⟩).mp g
    obtain ⟨rfl,rfl⟩ := p.2 _ _ _ _ _ mx mx' (cons_length h nk l j) (cons_length h nk r j') e o o'
    obtain ⟨rfl,rfl⟩ := cons_injection h nk l r j j'
    refine ⟨?_,rfl⟩
    rcases y with ⟨z₁,s₁⟩|⟨z₁,s₁⟩ <;> rcases y' with ⟨z₂,s₂⟩|⟨z₂,s₂⟩
    · exact s₁.trans s₂.symm
    · exact False.elim (h.zero_ne_one (z₁.symm.trans z₂))
    · exact False.elim (h.zero_ne_one (z₂.symm.trans z₁))
    · exact i s t (h.fmap m s₁).1 (h.fmap m s₂).1 ((h.fmap m s₁).2.trans (h.fmap m s₂).2.symm)

theorem packs_union (z : choice M) (nk : nat M k) (nn : nat M n)
    (a : ∃ G, packs M (M.succ k) n A G) (b : ∃ G, packs M (M.succ k) n B G) :
    ∃ K, packs M k n (cup M A B) K := by
  rcases comparable h z A B with ⟨f,m,i⟩|⟨f,m,i⟩
  · exact b.elim fun _ t => merged h nk nn m i t
  · rw [h.ext (cup M A B) (cup M B A) (fun _ => by rw [cup_ok h,cup_ok h,or_comm])]
    exact a.elim fun _ t => merged h nk nn m i t
end Brief824.Degree
