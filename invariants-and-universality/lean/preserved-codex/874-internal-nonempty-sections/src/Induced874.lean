import Inverse874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}
open F

namespace ZF
variable (z : ZF M) {I J C K L b H a G F x : M.obj}
include z

theorem restricted_KF (hi : KF M I) (hl : M.sub L I) : KF M L := by
  intro D e s B hb
  apply z.k_induction (P := fun A => M.sub A L → M.mem A D) hi _ (fun _ => e) _
    (fun i h => hl i (hb i h)) hb
  · obtain ⟨E,h⟩ := z.separation (.imp (.mem 0 1) (.mem 0 2))
      (push (M.power L) (fun _ => D)) (M.power I)
    simp only [impH,memH,push,z.power_spec] at h
    exact ⟨E,h⟩
  · intro A t V _ ih _ n hv vl
    have al : M.sub A L := fun y hy => vl y ((hv y).mpr (.inl hy))
    exact s _ _ _ al (ih al) (vl _ ((hv _).mpr (.inr rfl))) n hv

theorem orbit_exists (ag : action M C I a G) (hx : tuple M C I x) :
    ∃ o, orbit M C I G x o := by
  obtain ⟨E,he⟩ := z.maps_exists I (M.power C)
  let p := ex (both (.mem 0 2) (.all (.imp (.mem 0 4)
    (ex (ex (both (graphF 3 2 1) (both (graphF 7 1 0) (graphF 4 2 0))))))))
  obtain ⟨o,h⟩ := z.separation p (push G (push I (fun _ => x))) E
  simp only [p,exH,bothH,allH,impH,memH,graphH z,push] at h
  refine ⟨o,fun y => ?_⟩
  rw [h,he y]
  constructor
  · rintro ⟨hy,g,hg,q⟩
    have gm := (ag.2.2 _ hg).1
    have e (i : M.obj) (hi : M.mem i I) : M.app y i = M.app x (M.app g i) := by
      obtain ⟨j,t,gj,xt,yt⟩ := q i hi
      rw [z.app_eq hy yt,z.app_eq gm gj,z.app_eq hx.1 xt]
    refine ⟨⟨hy,fun i hi => ?_⟩,g,hg,e⟩
    rw [e i hi]
    exact hx.2 _ (gm.2 _ hi).1
  · rintro ⟨hy,g,hg,q⟩
    have gm := (ag.2.2 _ hg).1
    exact ⟨hy.1,g,hg,fun i hi => ⟨_,_,(gm.2 _ hi).2,
      (hx.1.2 _ (gm.2 _ hi).1).2,(z.graph_iff hy.1 hi).mpr (q _ hi)⟩⟩

theorem restrict_tuple (hx : tuple M C J x) (hl : M.sub L J) :
    ∃ y, tuple M C L y ∧ ∀ j, M.mem j L → M.app y j = M.app x j := by
  obtain ⟨y,hy,e⟩ := z.restrict hx.1 hl (fun i hi => (hx.1.2 _ (hl i hi)).1)
  refine ⟨y,⟨hy,fun j h => ?_⟩,e⟩
  rw [e _ h]
  exact hx.2 _ (hl j h)

theorem induced_exists (ag : action M C J b H) (hk : M.sub K J) (hl : M.sub L J) :
    ∃ F, Induced M H K L F := by
  obtain ⟨E,he⟩ := z.maps_exists L L
  let q := ex (both (.mem 0 2)
    (both (.all (.imp (.mem 0 4) (graphF 1 0 0)))
      (.all (.imp (.mem 0 5) (ex (both (graphF 3 1 0) (graphF 2 1 0)))))))
  obtain ⟨F,h⟩ := z.separation q (push H (push K (fun _ => L))) E
  simp only [q,exH,bothH,allH,impH,memH,graphH z,push] at h
  refine ⟨F,fun p => ?_⟩
  rw [h,he p]
  apply and_congr_right
  intro hp
  apply exists_congr
  intro g
  apply and_congr_right
  intro hg
  have gm := (ag.2.2 _ hg).1
  apply and_congr
  · exact forall_congr' fun j => forall_congr' fun hj => z.graph_iff gm (hk j hj)
  · apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    constructor
    · rintro ⟨v,hv,gv⟩
      exact (z.app_eq hp hv).trans (z.app_eq gm gv).symm
    · exact fun e => ⟨_,(hp.2 _ hj).2,(z.graph_iff gm (hl _ hj)).mpr e.symm⟩

theorem induced_action (ag : action M C J b H) (hk : M.sub K J)
    (hl : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K) (hf : Induced M H K L F) :
    ∃ bL, M.Map bL L C ∧ (∀ j, M.mem j L → M.app bL j = M.app b j) ∧
      action M C L bL F := by
  have lj : M.sub L J := fun j h => ((hl j).mp h).1
  obtain ⟨bL,bm,be⟩ := z.restrict ag.1 lj (fun j hj => (ag.1.2 _ (lj j hj)).1)
  refine ⟨bL,bm,be,bm,?_,?_⟩
  · obtain ⟨e,he,ee⟩ := ag.2.1
    obtain ⟨d,hd,ed⟩ := z.restrict (ag.2.2 _ he).1 lj
      (D := L) (fun i h => by rw [ee i (lj _ h)]; exact h)
    exact ⟨d,(hf _).mpr ⟨hd,e,he,fun i h => ee i (hk _ h),ed⟩,
      fun i h => (ed i h).trans (ee i (lj _ h))⟩
  intro p hp
  obtain ⟨pm,g,hg,gk,ge⟩ := (hf _).mp hp
  obtain ⟨_,gi,go,gd,gc⟩ := ag.2.2 _ hg
  refine ⟨pm,?_,?_,?_,?_⟩
  · intro x y hx hy e
    exact gi _ _ (lj _ hx) (lj _ hy) ((ge x hx).symm.trans (e.trans (ge y hy)))
  · intro y hy
    obtain ⟨x,hx,e⟩ := go y (lj _ hy)
    have xl : M.mem x L := by
      refine (hl x).mpr ⟨hx,fun k => ((hl y).mp hy).2 ?_⟩
      rw [← e,gk x k]; exact k
    exact ⟨x,xl,(ge x xl).trans e⟩
  · intro j hj
    rw [be j hj,be _ (pm.2 _ hj).1,ge _ hj]
    exact gd _ (lj _ hj)
  · intro q hq
    obtain ⟨qm,h,hh,hk',eh⟩ := (hf _).mp hq
    obtain ⟨d,hd,ed⟩ := gc _ hh
    obtain ⟨u,um,ue⟩ := z.compose qm pm
    refine ⟨u,(hf _).mpr ⟨um,d,hd,fun j hj => ?_,fun j hj => ?_⟩,ue⟩
    · rw [ed _ (hk _ hj),hk' _ hj,gk _ hj]
    · rw [ue _ hj,ge _ (qm.2 _ hj).1,eh _ hj,ed _ (lj _ hj)]

theorem induced_for_complement (ag : action M C J b H) (hk : M.sub K J)
    (hl : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K) :
    ∃ F bL, Induced M H K L F ∧ M.Map bL L C ∧
      (∀ j, M.mem j L → M.app bL j = M.app b j) ∧ action M C L bL F := by
  obtain ⟨F,hf⟩ := z.induced_exists ag hk (L := L) (fun j h => ((hl j).mp h).1)
  obtain ⟨bL,bm,be,ab⟩ := z.induced_action ag hk hl hf
  exact ⟨F,bL,hf,bm,be,ab⟩
end ZF
#print axioms ZF.orbit_exists
#print axioms ZF.induced_for_complement
end IU874
