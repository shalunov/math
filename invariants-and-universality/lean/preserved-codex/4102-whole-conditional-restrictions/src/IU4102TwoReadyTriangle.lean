import IU4102TwoTailReady
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o e N X p u v l h V₀ V₁ V₂ V₃ p₄ p₅ U₀ U₁ D D₀ D₁ D₂ : V}

/-- Lift each endpoint motion once. The resulting edge test works for
every source splice with the named prefix and the supplied tail. -/
theorem TwoReadyEdge.liftTests (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (la : le l a) (hb : le h a)
    (edge : TwoReadyEdge w a L W X p u v l h V₀ V₁ D D₀ D₁) :
    D₀ ∈ X ∧ D₁ ∈ X ∧ ∃ f g T, OpenParam w f ∧ OpenParam w g ∧ RealTests w T ∧
      ∀ x y b c r M N' Y Z, val f x b → val g y c → Passes w T r → val u r b → val v r c →
        val p x M → val p y N' → Y ∈ X → Z ∈ X → RawBelow D₀ Y l → RawBelow D₁ Z h →
        RawAfter a M Y l → RawAfter a N' Z h → MeetsByIndex w a L W V₀ V₁ D Y Z := by
  obtain ⟨_,_,_,_,A,B,mv₀,mv₁,ax,bx,low₀,low₁,T,tt,pass⟩ := edge
  obtain ⟨f,of',lift₀⟩ := mv₀.highLift H trees num bank chart la low₀ ax
  obtain ⟨g,og,lift₁⟩ := mv₁.highLift H trees num bank chart hb low₁ bx
  refine ⟨(chart.space _).mpr mv₀.source,(chart.space _).mpr mv₁.source,f,g,T,of',og,tt,?_⟩
  intro x y b c r M N' Y Z xb yc pr rb rc xm yn yx zx pre₀ pre₁ tail₀ tail₁
  obtain ⟨M',bm⟩ := total chart.fn (typed of'.fn xb).2
  obtain ⟨N'',cn⟩ := total chart.fn (typed og.fn yc).2
  obtain ⟨A',ax',pa,ta,move₀⟩ := lift₀ _ _ _ _ _ xb xm bm yx pre₀ tail₀
  obtain ⟨B',bx',pb,tb,move₁⟩ := lift₁ _ _ _ _ _ yc yn cn zx pre₁ tail₁
  obtain ⟨s,gs,ps,sa,sb⟩ := pass _ _ _ _ _ _ _ pr rb rc bm cn ax' bx' pa pb ta tb
  exact ⟨s,A',B',gs,ps,sa,sb,move₀,move₁⟩

/-- Select only three source tails for six endpoint motions. Each pair
of incident edges uses the very same completed source diagram. -/
theorem twoReadyTriangle (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (ad : AD w) (la : le l a) (hb : le h a)
    (left : TwoReadyEdge w a L W X p u v l h V₀ V₁ U₀ D₀ D₂)
    (right' : TwoReadyEdge w a L W X p u v l h V₂ V₃ U₁ D₁ D₂)
    (outer : TwoReadyEdge w a L W X p u v l l p₄ p₅ D D₀ D₁) :
    ∃ Y₀ Y₁ Y₂, RawBelow D₀ Y₀ l ∧ RawBelow D₁ Y₁ l ∧ RawBelow D₂ Y₂ h ∧
      ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ U₀ U₁ D Y₀ Y₁ Y₂ := by
  obtain ⟨d₀,d₂,_,_,_,o₀,o₂,t₀,lift₀⟩ := left.liftTests H trees num bank chart la hb
  obtain ⟨d₁,_,_,_,_,o₁,o₃,t₁,lift₁⟩ := right'.liftTests H trees num bank chart la hb
  obtain ⟨_,_,_,_,_,h₀,h₁,t₂,lift₂⟩ := outer.liftTests H trees num bank chart la la
  obtain ⟨x,y,z',r,s,t,gx,gy,gz,_,_,_,pr,ps,pt,link⟩ :=
    prod.triangleTransport H trees.nats ad o₀ o₂ o₁ o₃ h₀ h₁ t₀ t₁ t₂
  obtain ⟨_,xa⟩ := total o₀.fn gx
  obtain ⟨_,zb⟩ := total o₂.fn gz
  obtain ⟨_,yc⟩ := total o₁.fn gy
  obtain ⟨_,zd⟩ := total o₃.fn gz
  obtain ⟨_,xe⟩ := total h₀.fn gx
  obtain ⟨_,yf⟩ := total h₁.fn gy
  obtain ⟨ra,rb,sc,sd,te,tf⟩ := link _ _ _ _ _ _ xa zb yc zd xe yf
  obtain ⟨_,xm⟩ := total chart.fn gx
  obtain ⟨_,yn⟩ := total chart.fn gy
  obtain ⟨_,zo⟩ := total chart.fn gz
  obtain ⟨Y₀,a₀,p₀,b₀⟩ := chart.highSplice H trees.height la d₀ (typed chart.fn xm).2
  obtain ⟨Y₁,a₁,p₁,b₁⟩ := chart.highSplice H trees.height la d₁ (typed chart.fn yn).2
  obtain ⟨Y₂,a₂,p₂,b₂⟩ := chart.highSplice H trees.height hb d₂ (typed chart.fn zo).2
  exact ⟨Y₀,Y₁,Y₂,p₀,p₁,p₂,
    lift₀ _ _ _ _ _ _ _ _ _ xa zb pr ra rb xm zo a₀ a₂ p₀ p₂ b₀ b₂,
    lift₁ _ _ _ _ _ _ _ _ _ yc zd ps sc sd yn zo a₁ a₂ p₁ p₂ b₁ b₂,
    lift₂ _ _ _ _ _ _ _ _ _ xe yf pt te tf xm yn a₀ a₁ p₀ p₁ b₀ b₁⟩

#print axioms TwoReadyEdge.liftTests
#print axioms twoReadyTriangle
end IU4102.Native
