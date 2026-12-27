import IU611Retained

/-! Pruning preserves the tree axioms and the value of every retained
node on every input. No single sequence of witnesses is chosen for
all parameters. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}
variable {l n u m r : M.obj}

theorem intersect (a b : M.obj) : ∃ v, ∀ x, M.mem x v ↔ M.mem x a ∧ M.mem x b :=
  separate a (P:=fun x => M.mem x b) (by fo)

theorem cantorPoint (hc : Cantor M c) : ∃ x, M.mem x c := by
  have m : M.mem M.empty M.two := succMem.mpr (.inl (succMem.mpr (.inr rfl)))
  obtain ⟨x,hx⟩ := constStack m
  exact ⟨_,(hc _).mpr hx⟩

theorem prune (hc : Cantor M c) (k : CodeFor M a d t l f n) :
    ∃ u b g m, RealImage M c u ∧ CodeFor M a d u b g m := by
  obtain ⟨h,hh,real⟩ := truthIndex hc k
  obtain ⟨u,hu⟩ := retainedExists d t n h c
  obtain ⟨b,hb⟩ := intersect u l
  obtain ⟨m,hm⟩ := intersect u n
  obtain ⟨x,hx⟩ := cantorPoint hc
  obtain ⟨y,hy⟩ := constStack hx
  have sub : M.sub u t := fun _ e => ((hu _).mp e).1
  obtain ⟨od,rt,word,down,wf,_,_,labels,leaf,neg⟩ := id k.1
  have bl : M.sub b l := fun _ e => ((hb _).mp e).2
  obtain ⟨g,hg,gl⟩ := restrictFn labels bl
  have root : M.mem M.empty u := (hu _).mpr ⟨rt,_,hy,Trace.empty d t n h y⟩
  refine ⟨u,b,g,m,hu.real hc k.1 hh,
    ⟨od,root,fun _ e => word _ (sub _ e),?_,fun v p => wf v (subsetTrans p sub),
      fun _ e => ((hb _).mp e).1,fun _ e => ((hm _).mp e).1,hg,?_,?_⟩,?_⟩
  · intro w hw s hs sw
    obtain ⟨ht,z,hz,p⟩ := (hu _).mp hw
    exact (hu _).mpr ⟨down _ ht _ hs sw,_,hz,p.sub sw⟩
  · intro s hs
    obtain ⟨w,p⟩ := leaf _ (bl _ hs)
    rw [restricted labels hg gl hs]
    exact ⟨w,fun _ e => p _ (sub _ e)⟩
  · intro s hs
    obtain ⟨su,sn⟩ := (hm _).mp hs
    obtain ⟨e,w,hw,l,q⟩ := neg _ sn
    obtain ⟨w',hw',l',_⟩ := hu.next k.1 hh su hx (hh.2 _ hx).2 hw l (.inl sn)
    exact ⟨fun p => e (bl _ p),_,hw',l',fun _ hv hv' => (q _ (sub _ hv) hv').trans
      (q _ (sub _ hw') l').symm⟩
  intro z' hz
  obtain ⟨v,hv,eq⟩ := k.2 _ hz
  obtain ⟨x',hx',l⟩ := real _ hz _ hv
  obtain ⟨w,hw⟩ := intersect u v
  refine ⟨w,⟨fun _ e => ((hw _).mp e).1,?_⟩,(hw _).trans ((and_iff_right root).trans eq)⟩
  intro s hs
  have biff := (hb s).trans (and_iff_right hs)
  have miff := (hm s).trans (and_iff_right hs)
  rw [hw,and_iff_right hs,hv.2 _ (sub _ hs)]
  apply or_congr
  · rw [biff]
    apply and_congr_right
    intro sl
    rw [restricted labels hg gl (biff.mpr sl)]
  rw [biff,miff]
  apply or_congr
  · apply and_congr_right
    intro sn
    constructor
    · rintro ⟨p,hp,e,ne⟩
      obtain ⟨q,hq,r,_⟩ := hu.next k.1 hh hs hx' l hp e (.inl sn)
      obtain ⟨_,_,_,_,uniq⟩ := neg _ sn
      have eq := (uniq _ hp e).trans (uniq _ (sub _ hq) r).symm
      subst p
      exact ⟨_,hq,r,fun k => ne ((hw _).mp k).2⟩
    rintro ⟨q,hq,e,ne⟩
    exact ⟨_,sub _ hq,e,fun k => ne ((hw _).mpr ⟨hq,k⟩)⟩
  apply and_congr_right
  intro _
  apply and_congr_right
  intro ne
  constructor
  · rintro ⟨p,hp,e,k'⟩
    obtain ⟨q,hq,r,o⟩ := hu.next k.1 hh hs hx' l hp e (.inr k')
    exact ⟨_,hq,r,(hw _).mpr ⟨hq,o.resolve_left ne⟩⟩
  rintro ⟨q,hq,e,k'⟩
  exact ⟨_,sub _ hq,e,((hw _).mp k').2⟩

end IU611.L
