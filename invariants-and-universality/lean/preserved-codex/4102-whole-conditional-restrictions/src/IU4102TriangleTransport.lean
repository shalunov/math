import IU4102JointSlides
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V] {w u v f₀ f₂ f₁ f₃ g₀ g₁ T₀ T₁ T₂ : V}

/-- The three edges can have different open maps at each end. Each
vertex uses one stream for both of its incident edges. -/
theorem StreamProduct.triangleTransport (H : ZF V) (hw : omega w) (ad : AD w)
    (prod : StreamProduct w u v)
    (o₀ : OpenParam w f₀) (o₂ : OpenParam w f₂) (o₁ : OpenParam w f₁) (o₃ : OpenParam w f₃)
    (h₀ : OpenParam w g₀) (h₁ : OpenParam w g₁)
    (test₀ : RealTests w T₀) (test₁ : RealTests w T₁) (test₂ : RealTests w T₂) :
    ∃ x y z r s t, maps x w w ∧ maps y w w ∧ maps z w w ∧
      maps r w w ∧ maps s w w ∧ maps t w w ∧
      Passes w T₀ r ∧ Passes w T₁ s ∧ Passes w T₂ t ∧
      ∀ a b c d e f, val f₀ x a → val f₂ z b → val f₁ y c → val f₃ z d →
        val g₀ x e → val g₁ y f →
        val u r a ∧ val v r b ∧ val u s c ∧ val v s d ∧ val u t e ∧ val v t f := by
  have edge {g h T : V} (og : OpenParam w g) (oh : OpenParam w h) (test : RealTests w T) :
      ∃ A, RealTests w A ∧ ∀ x, maps x w w → Passes w A x →
        ∃ B, RealTests w B ∧ ∀ y, maps y w w → Passes w B y →
          ∃ r, maps r w w ∧ Passes w T r ∧ ∀ a b, val g x a → val h y b →
            val u r a ∧ val v r b := by
    obtain ⟨_,cp⟩ := prod.couple H hw og oh
    obtain ⟨_,gp,read⟩ := doubleTests H hw test cp.op cp.op
    obtain ⟨A,ga,get⟩ := prod.sections H hw ad gp
    refine ⟨A,ga,?_⟩
    intro x gx px
    obtain ⟨B,gb,run⟩ := get x gx px
    refine ⟨B,gb,?_⟩
    intro y gy py
    obtain ⟨p,xp,yp⟩ := prod.pair x y gx gy
    obtain ⟨r,pr⟩ := total cp.op.fn (typed prod.fst xp).1
    exact ⟨r,(typed cp.op.fn pr).2,(read p r r pr pr ((run p y xp yp).mp py)).1,
      fun a b => cp.run p r x y a b pr xp yp⟩
  have vertex {A B : V} (ga : RealTests w A) (gb : RealTests w B) :
      ∃ x, maps x w w ∧ Passes w A x ∧ Passes w B x := by
    obtain ⟨_,gc,read⟩ := intersectTests H hw ga gb
    obtain ⟨x,gx,pass⟩ := passRealTests H hw ad gc
    exact ⟨x,gx,(read x).mp pass⟩
  obtain ⟨_,a₀,xz⟩ := edge o₀ o₂ test₀
  obtain ⟨_,a₁,yz⟩ := edge o₁ o₃ test₁
  obtain ⟨_,a₂,xy⟩ := edge h₀ h₁ test₂
  obtain ⟨x,gx,px₀,px₂⟩ := vertex a₀ a₂
  obtain ⟨_,b₀,z₀⟩ := xz x gx px₀
  obtain ⟨_,b₂,y₂⟩ := xy x gx px₂
  obtain ⟨y,gy,py₁,py₂⟩ := vertex a₁ b₂
  obtain ⟨_,b₁,z₁⟩ := yz y gy py₁
  obtain ⟨z,gz,pz₀,pz₁⟩ := vertex b₀ b₁
  obtain ⟨r,gr,pr,readR⟩ := z₀ z gz pz₀
  obtain ⟨s,gs,ps,readS⟩ := z₁ z gz pz₁
  obtain ⟨t,gt,pt,readT⟩ := y₂ y gy py₂
  refine ⟨x,y,z,r,s,t,gx,gy,gz,gr,gs,gt,pr,ps,pt,?_⟩
  intro a b c d e f xa zb yc zd xe yf
  obtain ⟨ra,rb⟩ := readR a b xa zb
  obtain ⟨sc,sd⟩ := readS c d yc zd
  exact ⟨ra,rb,sc,sd,readT e f xe yf⟩

#print axioms StreamProduct.triangleTransport
end IU4102.Native
