import IU4102TwoTypes
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


/-- A map on representatives and the internal graph of their actual
output classes. No prescribed behavior on smaller prefixes. -/
structure RecodedClasses (w a X O R r t : V) : Prop where
  raw : graph r (el X) (el X)
  borel : Borel w O O r
  preserves : ∀ x y u v, val r x u → val r y v → (meet R a x y ↔ meet R a u v)
  classes : graph t (el X) (cls (el X) (meet R a))
  read : ∀ x u A, val r x u → (val t x A ↔ rawClass X R a u A)
  kernel : ∀ x y, x ∈ X → y ∈ X → (IU4101.kernel t x y ↔ meet R a x y)

theorem recodedClasses (H : ZF V) {w a X O R r : V}
    (eq : EquivOnSet X (meet R a))
    (gr : graph r (el X) (el X)) (br : Borel w O O r)
    (pr : ∀ x y u v, val r x u → val r y v → (meet R a x y ↔ meet R a u v)) :
    ∃ t, RecodedClasses w a X O R r t := by
  obtain ⟨c,gc,_,kc,ec⟩ := classGraph H eq.1 eq.2.1 eq.2.2
  obtain ⟨t,gt,et⟩ := chain H gr gc
  have atClass (x u A : V) (xu : val r x u) : val t x A ↔ val c u A := by
    exact (et x A).trans ⟨fun ⟨_,xv,vA⟩ => (unique gr xv xu) ▸ vA,fun uA => ⟨u,xu,uA⟩⟩
  refine ⟨t,gr,br,pr,gt,?_,?_⟩
  · intro x u A xu
    refine (atClass x u A xu).trans ⟨ec u A,?_⟩
    intro h
    obtain ⟨D,uD⟩ := total gc (typed gr xu).2
    have e := ext H fun y => (ec u D uD y).trans (h y).symm
    exact e ▸ uD
  · intro x y hx hy
    obtain ⟨u,xu⟩ := total gr hx
    obtain ⟨v,yv⟩ := total gr hy
    refine Iff.trans ?_ ((kc u v (typed gr xu).2 (typed gr yv).2).trans (pr x y u v xu yv).symm)
    exact exists_congr fun A => and_congr (atClass x u A xu) (atClass y v A yv)

theorem RecodedClasses.agrees {w a X O R r t f : V} (p : RecodedClasses w a X O R r t)
    (gf : fam f (cls (el X) (meet R a))) :
    ∀ x y, x ∈ X → y ∈ X → meet R a x y → Observed t f x y := by
  intro x y hx hy m
  obtain ⟨A,xA,yA⟩ := (p.kernel x y hx hy).mpr m
  obtain ⟨v,Av⟩ := total gf (typed p.classes xA).2
  exact ⟨A,A,v,xA,yA,Av,Av⟩

theorem RecodedClasses.observe {w a X O R r t f x y u v A D : V}
    (p : RecodedClasses w a X O R r t) (xu : val r x u) (yv : val r y v)
    (ua : rawClass X R a u A) (vd : rawClass X R a v D) :
    Observed t f x y ↔ IU4101.kernel f A D := by
  have xA := (p.read x u A xu).mpr ua
  have yD := (p.read y v D yv).mpr vd
  refine ⟨?_,fun ⟨z,az,dz⟩ => ⟨A,D,z,xA,yD,az,dz⟩⟩
  rintro ⟨A',D',z,xA',yD',az,dz⟩
  exact ⟨z,(unique p.classes xA' xA) ▸ az,(unique p.classes yD' yD) ▸ dz⟩

end IU4102.Native
