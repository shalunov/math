import IU845LanguageLink
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}

theorem one : One w o ↔ IU844.UnitMass w o := by
  have e : ∀ t, Frac w t ↔ ∃ i j, IU844.Fraction w i j t ∧ i ∈ₘ j := by
    intro t
    exact ⟨fun ⟨i,j,a,b,h,d⟩ => ⟨i,j,⟨a,b,⟨i,h⟩,d⟩,h⟩,
      fun ⟨i,j,⟨a,b,_,d⟩,h⟩ => ⟨i,j,a,b,h,d⟩⟩
  exact ⟨fun h t => (h t).trans (e t),fun h t => (h t).trans (e t).symm⟩

theorem denNonempty (d : Den β) : IU844.InhabitedSet d.val.val :=
  ⟨(0 : N β).val,d.property⟩

theorem rational (h : Code p l) : IU844.Rational β.w p := by
  obtain ⟨a,d,t,_⟩ := h
  exact ⟨_,_,a.mem,d.val.mem,denNonempty d,t⟩

theorem coded (β : Base M) (h : IU844.Rational β.w p) : ∃ l : Fr β, Code p l := by
  obtain ⟨a,d,aw,dw,⟨i,hi⟩,t⟩ := h
  have h' : (0 : N β) < ⟨d,dw⟩ := lt_of_le_of_ne (N.nn _) (by
    intro he
    have ez : EmptySet d := (show (0 : N β).val = d from congrArg N.val he) ▸ (N.zero (b := β))
    exact ez _ hi)
  exact ⟨_,⟨a,aw⟩,⟨⟨d,dw⟩,h'⟩,t,rfl⟩

theorem lt (c₁ : Code p l) (c₂ : Code q m) : IU844.FLt β.w p q ↔ l < m := by
  rw [← c₁.less c₂]
  constructor
  · rintro ⟨i,j,k,s,v,t,⟨_,_,_,h⟩,⟨_,_,_,g⟩,vw,tw,ml,mr,e⟩
    exact ⟨k,s,g,i,j,h,v,t,(mul β.Z vw).mpr ml,(mul β.Z tw).mpr mr,e⟩
  · obtain ⟨a,d,h,_⟩ := c₁
    obtain ⟨b,e,g,_⟩ := c₂
    rintro ⟨i,j,t,u,v,r,X,Y,mx,my,xy⟩
    obtain ⟨rfl,rfl⟩ := opInj t g
    obtain ⟨rfl,rfl⟩ := opInj r h
    exact ⟨_,_,_,_,X,Y,⟨a.mem,d.val.mem,denNonempty d,h⟩,
      ⟨b.mem,e.val.mem,denNonempty e,g⟩,mx.1,my.1,
      (mul β.Z mx.1).mp mx,(mul β.Z my.1).mp my,xy⟩

theorem finiteReal (h : Good β A) : IU844.FiniteReal β.w A := by
  obtain ⟨r,c⟩ := codeEx (1 : Fr β)
  refine ⟨fun p pa => ?_,⟨r,rational c,fun ra => lt_irrefl _ (h.lt ⟨r,ra,c⟩)⟩,?_⟩
  · obtain ⟨_,cp⟩ := codeFrac β (h.1 _ pa)
    exact rational cp
  intro p
  constructor
  · intro pa
    obtain ⟨q,qa,pq⟩ := (h.2 _ (h.1 _ pa)).mp pa
    obtain ⟨_,cp⟩ := codeFrac β (h.1 _ pa)
    obtain ⟨_,cq⟩ := codeFrac β (h.1 _ qa)
    exact ⟨q,qa,(lt cp cq).mpr ((cp.less cq).mp pq)⟩
  · rintro ⟨q,qa,pq⟩
    have rp : IU844.Rational β.w p := by
      obtain ⟨a,b,_,_,_,_,rp,_⟩ := pq
      exact ⟨a,b,rp⟩
    obtain ⟨_,cp⟩ := coded β rp
    obtain ⟨_,cq⟩ := codeFrac β (h.1 _ qa)
    exact h.mem cp ⟨q,qa,cq⟩ ((lt cp cq).mp pq)

theorem unitCut (β : Base M) (h : IU844.FiniteReal β.w A)
    (bnd : ∀ p, p ∈ₘ A → Frac β.w p) : Good β A := by
  refine ⟨bnd,?_⟩
  intro p fp
  obtain ⟨_,cp⟩ := codeFrac β fp
  refine (h.2.2 p).trans ?_
  change (∃ q, q ∈ₘ A ∧ IU844.FLt β.w p q) ↔ _
  apply exists_congr
  intro q
  apply and_congr_right
  intro qa
  obtain ⟨_,cq⟩ := codeFrac β (bnd _ qa)
  exact (lt cp cq).trans (cp.less cq).symm

theorem sumCode (c₁ : Code p l) (c₂ : Code q m) :
    ∃ t, IU844.FSum β.w p q t ∧ Code t (l+m) := by
  obtain ⟨a,d,⟨i,j,k,s,v,u,op,oq,iv,ku,ad,jd⟩,e,_⟩ := c₁.sum c₂
  obtain ⟨b,c,h,_⟩ := c₁
  obtain ⟨r,f,g,_⟩ := c₂
  obtain ⟨rfl,rfl⟩ := opInj op h
  obtain ⟨rfl,rfl⟩ := opInj oq g
  obtain ⟨t,ot⟩ := β.Z.hasOP a.val d.val.val
  exact ⟨t,⟨_,_,_,_,_,_,_,_,⟨b.mem,c.val.mem,denNonempty c,h⟩,
    ⟨r.mem,f.val.mem,denNonempty f,g⟩,iv.1,ku.1,(mul β.Z iv.1).mp iv,
    (mul β.Z ku.1).mp ku,(add ad.1).mp ad,(mul β.Z jd.1).mp jd,
    a.mem,d.val.mem,denNonempty d,ot⟩,a,d,ot,e⟩

theorem ofSum (c₁ : Code p l) (c₂ : Code q m) (e : IU844.FSum β.w p q t) :
    Code t (l+m) := by
  obtain ⟨a,d,_,eq,unique⟩ := c₁.sum c₂
  obtain ⟨i,j,k,s,v,u,r,f,⟨_,_,_,op⟩,⟨_,_,_,oq⟩,vw,uw,iv,ku,ad,jd,rw,fw,_,ot⟩ := e
  obtain ⟨rfl,rfl⟩ := unique r f ⟨i,j,k,s,v,u,op,oq,(mul β.Z vw).mpr iv,
    (mul β.Z uw).mpr ku,(add rw).mpr ad,(mul β.Z fw).mpr jd⟩
  exact ⟨a,d,ot,eq⟩

end IU845.Join
