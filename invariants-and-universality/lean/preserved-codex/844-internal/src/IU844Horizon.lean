import IU844BoundRange
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D T I P n i j r k N t : M} {G : M → M → M → Prop}
set_option maxHeartbeats 28000000
set_option maxRecDepth 8000

/-- The input data of one sampling experiment. -/
structure Experiment (w c b D T I P n i : M) (G : M → M → M → Prop) : Prop where
  zf : ZF M
  hw : Omega w
  bits : Two b
  space : FuncSpace w b c
  hd : DoubleRun w D
  table : LotteryTable w c T
  strategy : ∃ A, Wins w A I True
  src : Source w c T G
  play : Samples w c b D T I G P
  time : App D n i

def OfferAt (P i r k : M) : Prop := ∃ p, App P r p ∧ App p i k

def InRange (w D n m N : M) : Prop :=
  ∀ a j, a ∈ᵐ m → PairCode w D n a j → j ∈ᵐ N

def Ready (w c D P n i : M) (G : M → M → M → Prop) (r N : M) : Prop :=
  ∃ k L m, OfferAt P i r k ∧ G n k L ∧ Width w L m ∧ k ∈ᵐ N ∧ InRange w D n m N ∧
    ∀ t, t ∈ᵐ c → PrefixEq r t N → OfferAt P i t k

theorem FO.offerAt (P i : M) : Internal₂ (OfferAt P i) := by
  intro α x y hx hy
  unfold OfferAt
  inside

theorem FO.range (w D n : M) : Internal₂ (InRange w D n) := by
  intro α m N hm hn
  unfold InRange
  repeat' first | apply FO.pairCode | in_step

theorem FO.ready (w c D P n i : M) (d : Internal₃ G) : Internal₂ (Ready w c D P n i G) := by
  intro α r N hr hn
  unfold Ready
  repeat' first | apply FO.offerAt | apply d | apply FO.width | apply FO.range | apply FO.pref | in_step

namespace Experiment
variable (e : Experiment w c b D T I P n i G)
include e

theorem nw : n ∈ᵐ w := e.hd.1.1.domain e.time
theorem iw : i ∈ᵐ w := e.hd.1.2 n i e.nw e.time

theorem index (hr : r ∈ᵐ c) : ∃ k, k ∈ᵐ w ∧ OfferAt P i r k := by
  obtain ⟨p,rp⟩ := e.play.1.total hr
  have mp := (e.play.2 _ _ rp).1
  obtain ⟨k,pk⟩ := mp.1.total e.iw
  exact ⟨k,mp.2 i k e.iw pk,p,rp,pk⟩

theorem indexUnique {l : M} (a : OfferAt P i r k) (b' : OfferAt P i r l) : k = l := by
  obtain ⟨p,hp,pk⟩ := a
  obtain ⟨q,hq,ql⟩ := b'
  obtain rfl := e.play.1.unique hp hq
  exact (e.play.2 r p hp).1.1.unique pk ql

theorem horizon (hj : j ∈ᵐ w) :
    ∃ N, N ∈ᵐ w ∧ Sub j N ∧ ∀ r, r ∈ᵐ c → Ready w c D P n i G r N := by
  let bad := fun r m => m ∈ᵐ w ∧ (¬ Sub j m ∨ ¬ Ready w c D P n i G r m)
  have db : Internal₂ bad := by
    intro α x y hx hy
    have dr : Internal₂ (Ready w c D P n i G) := FO.ready w c D P n i e.src.1
    unfold bad Sub
    repeat' first | apply dr | in_step
  have lb : LocallyBounded w c bad := by
    intro r hr
    obtain ⟨k,kw,p,rp,pk⟩ := e.index hr
    obtain ⟨A,win⟩ := e.strategy
    obtain ⟨l,sl,lw⟩ := e.hw.1.2 i e.iw
    obtain ⟨d,hd,near⟩ :=
      e.play.continuous e.src e.zf e.hw e.hd e.bits e.space win rp lw
    have read : ∀ t, t ∈ᵐ c → PrefixEq r t d → OfferAt P i t k := by
      intro t ht eq
      obtain ⟨q,tq⟩ := e.play.1.total ht
      exact ⟨q,tq,(near t q ht tq eq i sl.mem k).1 pk⟩
    obtain ⟨⟨L,hL,_⟩,spec⟩ := e.src.2 n k e.nw kw
    obtain ⟨m,wide⟩ := (spec L hL).1.width e.zf
    have dp : Internal₂ (PairCode w D n) := fun hx hy => FO.pairCode w D (FO.const n) hx hy
    have tt : ∀ a, a ∈ᵐ m → ∃ u, u ∈ᵐ w ∧ PairCode w D n a u := by
      intro a ha
      obtain ⟨u,hu,_⟩ := e.hd.pairTotal e.zf e.hw e.nw (e.zf.natSub e.hw wide.1 a ha)
      exact ⟨u,hu.value,hu⟩
    obtain ⟨v,hv,bound⟩ := e.zf.finiteBound e.hw wide.1 _ dp tt
    obtain ⟨k',sk,hw'⟩ := e.hw.1.2 k kw
    obtain ⟨a,ha,da,va⟩ := e.zf.upper e.hw hd hv
    obtain ⟨b',hb,jb,kb⟩ := e.zf.upper e.hw hj hw'
    obtain ⟨u,hu,au,bu⟩ := e.zf.upper e.hw ha hb
    refine ⟨d,u,hd,hu,?_⟩
    intro x y xc ex err
    by_contra yu
    have uy := (e.zf.natLE e.hw hu err.1).2 (by
      rcases e.zf.trichotomy e.hw hu err.1 with h|h|h
      · exact .inl h
      · exact .inr h
      · exact absurd h yu)
    apply (err.2.resolve_left (fun h => h ((jb.trans bu).trans uy)))
    refine ⟨k,L,m,read x xc ex,hL,wide,uy k (bu k (kb k sk.mem)),?_,?_⟩
    · intro q s qm code
      obtain ⟨z,hz,cz⟩ := bound q qm
      obtain rfl := (e.hd.pairTotal e.zf e.hw e.nw
        (e.zf.natSub e.hw wide.1 q qm)).unique code cz
      exact uy s (au s (va s hz))
    · exact fun y yc ey => read y yc (ex.trans (ey.shorten ((da.trans au).trans uy)))
  obtain ⟨N,hn,ok⟩ := lb.uniform e.zf e.hw ⟨b,e.bits,e.space⟩ db
  have all : ∀ r, r ∈ᵐ c → Sub j N ∧ Ready w c D P n i G r N := by
    intro r rc
    have no : ¬ (¬ Sub j N ∨ ¬ Ready w c D P n i G r N) :=
      fun h => e.zf.not_mem_self N (ok r N rc ⟨hn,h⟩)
    exact ⟨Classical.byContradiction (fun h => no (.inl h)),
      Classical.byContradiction (fun h => no (.inr h))⟩
  obtain ⟨z,o,_,so,sb⟩ := e.bits
  obtain ⟨t,gt,rep⟩ := e.zf.constant w z
  have tc := (e.space t).2 ⟨gt,fun a v _ app =>
    ((rep a v).1 app).2.symm ▸ sb.sub z so.mem⟩
  exact ⟨N,hn,(all t tc).1,fun r rc => (all r rc).2⟩

end Experiment
end IU844
