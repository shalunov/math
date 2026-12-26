import IU4103StageInvariant
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}

theorem succLast (H : ZF V) (ot : ord t) (st : succ b t) : lastBase t b := by
  have bt := (st b).mpr (.inr rfl)
  obtain ⟨d,td⟩ := tailExists H b ot
  refine ⟨bt,⟨d,td,?_⟩,?_⟩
  · intro x xb h
    obtain ⟨_,f,hf,_,inc⟩ := td
    obtain ⟨_,_,gg,onto,mon⟩ := h
    obtain ⟨i,ix⟩ := onto x (ot.1 _ bt _ xb) (irr H _)
    obtain ⟨j,jb⟩ := onto b bt (asymm H xb)
    have ij := (mon _ _ _ _ ix jb).mpr xb
    have force (k : V) (kd : k ∈ d) : val f k b := by
      obtain ⟨y,ky⟩ := total hf kd
      obtain ⟨yt,yb⟩ := (typed hf ky).2
      exact (((st y).mp yt).elim (fun l => (yb l).elim) id : y = b) ▸ ky
    exact irr H b ((inc i j b b (force i (typed gg ix).1)
      (force j (typed gg jb).1)).mp ij)
  · intro x xt bx e h
    rcases (st x).mp xt with l|l
    · exact (irr H _ (bx _ l)).elim
    · exact l.symm ▸ h

theorem succLow (st : succ b t)
    (gh : vector h θ b) (gj : vector j θ t)
    (e : ∀ i y, val j i y ↔ i ∈ θ ∧ raise J t h i y)
    (js : sup j S s) (bs : b ∉ s) : sup h S s := by
  have bt := (st b).mpr (.inr rfl)
  have eq (i y : V) (si : i ∈ S) (iy : val j i y) : val h i y := by
    rcases ((e i y).mp iy).2 with ⟨_,k⟩|k
    · subst y; exact (bs ((js b).mpr ⟨i,t,si,iy,bt⟩)).elim
    · exact k.2
  intro x
  constructor
  · intro k
    obtain ⟨i,y,si,iy,xy⟩ := (js x).mp k
    exact ⟨i,y,si,eq i y si iy,xy⟩
  · rintro ⟨i,y,si,iy,xy⟩
    obtain ⟨z,iz⟩ := total gj (typed gh iy).1
    exact (js x).mpr ⟨i,z,si,iz,(unique gh iy (eq i z si iz)) ▸ xy⟩

theorem successorSolved (H : ZF V) (oa : ord a) (ot : ord t) (ta : le t a)
    (mo : rowMono Q a) (rules' : rules R θ) (st : succ b t)
    (sys : ∀ w, w ∈ J ↔ competing Q a θ R C t w)
    (old : solved Q a θ R C b h) (gj : vector j θ t)
    (e : ∀ i y, val j i y ↔ i ∈ θ ∧ raise J t h i y) :
    solved Q a θ R C t j := by
  have lb := succLast H ot st
  have gh := vNarrow H oa (ordMember ot lb.1) old.1.1.1 old.1.2.1
  have keep : advances θ h j :=
    fun _ _ _ _ => successorKeeps ot gj (vWide ot (.inl lb.1) gh) e
  have reach : reachesAll Q a θ R C t j := by
    intro S hs r
    obtain ⟨k,g,s⟩ := truncate H oa ot ta mo r
    obtain ⟨x,p,_⟩ := supExists H ot gj S
    have w := reachesSuccessor H ot st hs gj e (fun w hw =>
      vNarrow H oa ot ((sys w).mp hw).1.1 ((sys w).mp hw).2.1)
      ⟨k,(sys k).mpr g,s⟩ p
    exact w ▸ p
  have cov := extendCover H oa ot lb old keep reach
  refine ⟨⟨⟨vWide oa ta gj,?_⟩,fun _ _ _ k => subOfLe ot (typed gj k).2,
    successorCaps e old.1.2.2 (fun k m => ((sys k).mp m).2.2)⟩,cov⟩
  intro p S T Z hp hr
  obtain ⟨sθ,_,_⟩ := ruleData rules' hp hr
  obtain ⟨s,js,_⟩ := supExists H ot gj S
  obtain ⟨v,jt,vt⟩ := supExists H ot gj T
  obtain ⟨d,ds⟩ := tailExists H s (ordSup ot gj jt)
  refine ⟨s,v,d,js,jt,ds,?_⟩
  by_cases high : b ∈ v
  · obtain ⟨i,y,ti,iy,by'⟩ := (jt b).mp high
    have k : eligible J t i ∧ y = t := by
      rcases ((e _ _).mp iy).2 with l|l
      · exact l
      · exact (irr H b (subOfLe (ordMember ot lb.1) (typed gh l.2).2 _ by')).elim
    obtain ⟨⟨w,wJ,wi⟩,yt⟩ := k
    subst y
    have tv : sub t v := boundSup jt i t ti iy
    have eq := subEq H vt tv
    subst v
    have gw := (sys w).mp wJ
    obtain ⟨u,supw,_⟩ := supExists H oa gw.1.1 T
    exact atTopRule H oa ot ta mo hp hr sθ cov
      ⟨w,u,gw.1,gw.2.2,supw,boundSup supw i t ti wi⟩ js ds
  · obtain ⟨x,sx,_⟩ := supExists H oa old.1.1.1 S
    exact inheritedRule H oa mo old.1.1 hp hr (succLow st gh gj e jt high)
      sx (keep S sθ x s sx js) ds
end IU4103
