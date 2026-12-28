import IU4102NativeJointMiss
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W X O R B E θ F₀ t J k p₀ p₁ C Q P A G K M F' Y q : V}

/-- A single test list for all observers above the split on the original chart. -/
def TestsNegative (w F₀ t J k p₀ p₁ D : V) : Prop :=
  RealTests w D ∧ ∀ r i f b x y, Passes w D r → val F₀ i f → val J i b →
    k ∈ b → val p₀ r x → val p₁ r y → ¬ Observed t f x y

def testsNegativeF (w F₀ t J k p₀ p₁ D : Nat) : F :=
  both (internalRealTestsF w D) (.all (.all (.all (.all (.all (.all
    (.imp (internalPassesF (w+6) (D+6) 5) (.imp (valF (F₀+6) 4 3)
      (.imp (valF (J+6) 4 2) (.imp (.mem (k+6) 2) (.imp (valF (p₀+6) 5 1)
        (.imp (valF (p₁+6) 5 0) (.imp (observedF (t+6) 3 1 0) .bot)))))))))))))

theorem testsNegativeS (s : Nat → V) (w F₀ t J k p₀ p₁ D : Nat) :
    sat (testsNegativeF w F₀ t J k p₀ p₁ D) s ↔
      TestsNegative (s w) (s F₀) (s t) (s J) (s k) (s p₀) (s p₁) (s D) := by
  simp only [testsNegativeF,TestsNegative,andS,internalRealTestsS,sat,internalPassesS,
    valS,observedS,Not,push]

def ResidualNegative (w F₀ t J k p₀ p₁ : V) : Prop :=
  ∃ D, TestsNegative w F₀ t J k p₀ p₁ D

def residualNegativeF (w F₀ t J k p₀ p₁ : Nat) : F :=
  ex (testsNegativeF (w+1) (F₀+1) (t+1) (J+1) (k+1) (p₀+1) (p₁+1) 0)

theorem residualNegativeS (s : Nat → V) (w F₀ t J k p₀ p₁ : Nat) :
    sat (residualNegativeF w F₀ t J k p₀ p₁) s ↔
      ResidualNegative (s w) (s F₀) (s t) (s J) (s k) (s p₀) (s p₁) := by
  simp only [residualNegativeF,ResidualNegative,exS,testsNegativeS,push]

/-- The exceptional set is internal. If it fills a window then the chart's
index windows preclude a window in its complement, contradicting the
simultaneous negative colors on an open parametrization. -/
theorem AllCutMisses.residualNegative (H : ZF V) (hw : omega w) (ad : AD w)
    (ha : ord a) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (ch : RawChart w X p₀ p₁) (win : IndexWindows w a L W p₀ p₁)
    (miss : AllCutMisses w F₀ t J k p₀ p₁) :
    ResidualNegative w F₀ t J k p₀ p₁ := by
  obtain ⟨ℝ,hℝ⟩ := graphSpace H w w
  obtain ⟨Z,hZ⟩ := sep H ℝ
    (fun r => ∃ i f b, val F₀ i f ∧ val J i b ∧ k ∈ b ∧ PairHit t f p₀ p₁ r)
    (ex (ex (ex (both (valF 4 2 1) (both (valF 5 2 0) (both (.mem 6 0)
      (pairHitF 7 1 8 9 3)))))))
    (push F₀ (push J (push k (push t (push p₀ fun _ => p₁)))))
    (by intro; simp only [exS,andS,valS,sat,pairHitS,push])
  rcases windowOrResidual H hw ad Z with ⟨x,l,gx,lw,A₀,ta,bad⟩|⟨D,td,good⟩
  · obtain ⟨Z',hZ'⟩ := sep H ℝ (fun r => r ∉ Z) (.imp (.mem 0 1) .bot)
      (fun _ => Z) (by intro; simp only [sat,Not,push])
    rcases windowOrResidual H hw ad Z' with ⟨y,m,gy,mw,B₀,tb,yes⟩|⟨U,tu,no⟩
    case inr =>
      obtain ⟨g,T,og,tt,read⟩ := miss
      obtain ⟨D,td,pull⟩ := doubleTests H hw tu og og
      obtain ⟨V',tv,combine⟩ := intersectTests H hw tt td
      obtain ⟨r,gr,ok⟩ := passRealTests H hw ad tv
      obtain ⟨s,rs⟩ := total og.fn gr
      have gs := (typed og.fn rs).2
      obtain ⟨tr',dr⟩ := (combine r).mp ok
      apply False.elim
      apply no s gs (pull r s s rs rs dr).1
      refine (hZ' s).mpr ⟨(hℝ s).mpr gs,?_⟩
      intro sz
      obtain ⟨_,i,f,b,fi,ib,kb,u,v,su,sv,hit⟩ := (hZ s).mp sz
      exact read r s i f b u v tr' rs fi ib kb su sv hit
    obtain ⟨d,dw,ld,md⟩ := jointLength H hw lw mw
    obtain ⟨g₀,g₁,o₀,o₁,wx,wy,act⟩ := win x y d gx gy dw
    obtain ⟨U,tu,combine⟩ := intersectTests H hw ta tb
    obtain ⟨D,td,pull⟩ := doubleTests H hw tu o₀ o₁
    obtain ⟨r,gr,ok⟩ := passRealTests H hw ad td
    obtain ⟨s,rs⟩ := total o₀.fn gr
    obtain ⟨j,rj⟩ := total o₁.fn gr
    obtain ⟨ps,pj⟩ := pull r s j rs rj ok
    have gs := (typed o₀.fn rs).2
    have gj := (typed o₁.fn rj).2
    obtain ⟨_,i,f,b,fi,ib,kb,u,v,su,sv,hit⟩ := (hZ s).mp
      (bad s gs ((wx r s rs).cut ld) ((combine s).mp ps).1)
    have no := ((hZ' j).mp (yes j gj ((wy r j rj).cut md) ((combine j).mp pj).2)).2
    obtain ⟨u',ju⟩ := total ch.1 gj
    obtain ⟨v',jv⟩ := total ch.2 gj
    obtain ⟨left,right⟩ := act r s j rs rj
    have hit' := (data.observedReindexed H hw ha lad tw gt rt
      (left u u' su ju) (right v v' sv jv)).mp hit
    exact (no ((hZ j).mpr ⟨(hℝ j).mpr gj,i,f,b,fi,ib,kb,u',v',ju,jv,hit'⟩)).elim
  refine ⟨D,td,?_⟩
  intro r i f b x y pass fi ib kb rx ry hit
  have gr := (typed ch.1 rx).1
  exact good r gr pass ((hZ r).mpr ⟨(hℝ r).mpr gr,i,f,b,fi,ib,kb,x,y,rx,ry,hit⟩)

/-- Use one ordered-pair window before testing individual observers. The
ordinal indexing the family may have any size in the model. -/
theorem IndexWindows.residualNegative (H : ZF V) (hw : omega w) (ad : AD w)
    (ha : ord a) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (oθ : ord θ) (ls : MapList X R a θ F₀)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (ch : RawChart w X p₀ p₁) (win : IndexWindows w a L W p₀ p₁)
    (each : ∀ i f b, val F₀ i f → val J i b → k ∈ b → ResidualMiss w t f p₀ p₁) :
    ResidualNegative w F₀ t J k p₀ p₁ := by
  have eq := data.equivalence (u := a) (D := X) (fun _ h => h) (fun _ h => h)
  have ker : ∀ x y, x ∈ X → y ∈ X → (kernel t x y ↔ meet R a x y) := by
    intro x y hx hy
    constructor
    · rintro ⟨D,xd,yd⟩
      exact ((rt x D xd y).mp ((rt y D yd y).mpr ⟨hy,eq.1 y hy⟩)).2
    intro xy
    obtain ⟨D,xd⟩ := total gt hx
    obtain ⟨T,yt⟩ := total gt hy
    have dt : D = T := ext H fun b => (rt x D xd b).trans ((and_congr_right fun hb =>
      ⟨fun xb => eq.2.2 y x b hy hx hb (eq.2.1 x y hx hy xy) xb,
       fun yb => eq.2.2 x y b hx hy hb xy yb⟩).trans (rt y T yt b).symm)
    exact ⟨T,dt ▸ xd,yt⟩
  have cw := orderedPairWindow H hw ad oθ ls gt ker ch
    (data.jointOfIndexWindows H hw ha lad tw win)
  exact (cw.allCutMisses H hw ad ch each).residualNegative H hw ad ha data lad tw gt rt ch win

#print axioms testsNegativeS
#print axioms residualNegativeS
#print axioms AllCutMisses.residualNegative
#print axioms IndexWindows.residualNegative
end IU4102.Native
