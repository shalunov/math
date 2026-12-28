import IU4102NativeIndependentColors
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W X O R B E I z o N θ F₀ t T S p u v J k p₀ p₁ C Q P A G K M F' Y q e : V}

/-- One exceptional set, internal even for an arbitrary ordinal family. -/
def WrongCut (F₀ J t p₀ p₁ k r : V) : Prop :=
  ∃ i f b, val F₀ i f ∧ val J i b ∧ ¬ (PairHit t f p₀ p₁ r ↔ le b k)

def wrongCutF (F₀ J t p₀ p₁ k r : Nat) : F :=
  ex (ex (ex (both (valF (F₀+3) 2 1) (both (valF (J+3) 2 0)
    (.imp (iffF (pairHitF (t+3) 1 (p₀+3) (p₁+3) (r+3))
      (alt (.mem 0 (k+3)) (.eq 0 (k+3)))) .bot)))))

theorem wrongCutS (s : Nat → V) (F₀ J t p₀ p₁ k r : Nat) :
    sat (wrongCutF F₀ J t p₀ p₁ k r) s ↔
      WrongCut (s F₀) (s J) (s t) (s p₀) (s p₁) (s k) (s r) := by
  simp only [wrongCutF,WrongCut,exS,andS,valS,sat,iffS,pairHitS,orS,le,Not,push]

/-- No reparametrization. All observers are read on the original chart. -/
def ResidualVector (w F₀ t J k p₀ p₁ : V) : Prop :=
  ∃ D, RealTests w D ∧ ∀ r i f b x y, Passes w D r → val F₀ i f →
    val J i b → val p₀ r x → val p₁ r y → (Observed t f x y ↔ le b k)

theorem AllCutColors.residualVector (H : ZF V) (hw : omega w) (ad : AD w)
    (ha : ord a) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (ch : RawChart w X p₀ p₁) (win : IndexWindows w a L W p₀ p₁)
    (colors : AllCutColors w F₀ t J k p₀ p₁) :
    ResidualVector w F₀ t J k p₀ p₁ := by
  obtain ⟨ℝ,hℝ⟩ := graphSpace H w w
  obtain ⟨Z,hZ⟩ := sep H ℝ (WrongCut F₀ J t p₀ p₁ k) (wrongCutF 1 2 3 4 5 6 0)
    (push F₀ (push J (push t (push p₀ (push p₁ fun _ => k)))))
    (by intro; simp only [wrongCutS,push])
  rcases windowOrResidual H hw ad Z with ⟨x,l,gx,lw,A₀,ta,bad⟩|⟨D,td,good⟩
  · obtain ⟨g,T,og,tt,read⟩ := colors
    obtain ⟨Z',hZ'⟩ := sep H ℝ (fun r => r ∉ Z) (.imp (.mem 0 1) .bot)
      (fun _ => Z) (by intro; simp only [sat,Not,push])
    rcases windowOrResidual H hw ad Z' with ⟨y,m,gy,mw,B₀,tb,yes⟩|⟨U,tu,no⟩
    case inr =>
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
      obtain ⟨_,i,f,b,fi,ib,wrong⟩ := (hZ s).mp sz
      obtain ⟨x₀,sx₀⟩ := total ch.1 gs
      obtain ⟨x₁,sx₁⟩ := total ch.2 gs
      have eq := read r s i f b x₀ x₁ tr' rs fi ib sx₀ sx₁
      exact wrong ⟨fun hit => eq.mp (hit.read ch sx₀ sx₁),
        fun bk => ⟨x₀,x₁,sx₀,sx₁,eq.mpr bk⟩⟩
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
    obtain ⟨_,i,f,b,fi,ib,no⟩ := (hZ s).mp
      (bad s gs ((wx r s rs).cut ld) ((combine s).mp ps).1)
    have good := ((hZ' j).mp (yes j gj ((wy r j rj).cut md) ((combine j).mp pj).2)).2
    have cut : PairHit t f p₀ p₁ j ↔ le b k := Classical.byContradiction fun wrong =>
      good ((hZ j).mpr ⟨(hℝ j).mpr gj,i,f,b,fi,ib,wrong⟩)
    obtain ⟨s₀,ss₀⟩ := total ch.1 gs
    obtain ⟨s₁,ss₁⟩ := total ch.2 gs
    obtain ⟨j₀,jj₀⟩ := total ch.1 gj
    obtain ⟨j₁,jj₁⟩ := total ch.2 gj
    obtain ⟨left,right⟩ := act r s j rs rj
    have eq := data.observedReindexed (f := f) H hw ha lad tw gt rt
      (left s₀ j₀ ss₀ jj₀) (right s₁ j₁ ss₁ jj₁)
    exact (no ((show PairHit t f p₀ p₁ s ↔ Observed t f s₀ s₁ from
      ⟨fun hit => hit.read ch ss₀ ss₁, fun hit => ⟨s₀,s₁,ss₀,ss₁,hit⟩⟩).trans
      (eq.trans ⟨fun hit => cut.mp ⟨j₀,j₁,jj₀,jj₁,hit⟩,fun bk =>
        (cut.mpr bk).read ch jj₀ jj₁⟩))).elim
  refine ⟨D,td,?_⟩
  intro r i f b x y pass fi ib rx ry
  have gr := (typed ch.1 rx).1
  have eq : PairHit t f p₀ p₁ r ↔ le b k := Classical.byContradiction fun no =>
    good r gr pass ((hZ r).mpr ⟨(hℝ r).mpr gr,i,f,b,fi,ib,no⟩)
  exact ⟨fun hit => eq.mp ⟨x,y,rx,ry,hit⟩,fun bk => (eq.mpr bk).read ch rx ry⟩

theorem ObserverDisagreement.independentVector (H : ZF V) (hw : omega w)
    (ad : AD w) (ha : ord a) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (oθ : ord θ) (ls : MapList X R a θ F₀)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (obs : ObserverDisagreement w a L W X O R B E I z o N θ F₀ t T S p u v J)
    (ka : k ∈ a) :
    ∃ S' g p₀ p₁, (∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) ∧
      IndependentChart w X p u v S' g p₀ p₁ ∧ ResidualVector w F₀ t J k p₀ p₁ := by
  obtain ⟨S',g,l,r,mask,ind,colors⟩ :=
    obs.actualIndependentColors H hw ad ha data lad tw num bank chart oθ ls gt rt ka
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  exact ⟨S',g,l,r,mask,ind,colors.residualVector H hw ad ha data lad tw gt rt ind.graphs
    (ind.indexWindows H num bank trees chart mask (ha.1 k ka))⟩

#print axioms AllCutColors.residualVector
#print axioms ObserverDisagreement.independentVector
end IU4102.Native
