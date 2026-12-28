import IU4102AgreementInjection
import IU4102CommonDescent
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Transport the one-way agreement of all class readers through the
quotient identification. A single injection works for the entire family. -/
theorem positivePullback (H : ZF V) {w X O R a Q P p θ S K : V}
    (_ha : ord a) (G : PrefixGeometry Q a P) (present : Presentation w X O R a Q P p)
    (dom : internal (row Q a)) (_oθ : ord θ) (leg : legal Q a θ S K)
    (positive : ∀ F₀, MapList X R a θ F₀ → ∃ r J t m',
      graph J (el θ) (fun b => le b a) ∧ RecodedClasses w a X O R r t ∧
      InducedInjection X R a t m' ∧ PositiveImage X R a F₀ J m') :
    ∃ j m, graph j (el θ) (fun r => le r a) ∧ graph m (row Q a) (row Q a) ∧ inj m ∧
      ∀ i r x y b c, val j i r → val m x b → val m y c → meet P r x y → rel K i b c := by
  obtain ⟨D,hD⟩ := dom
  obtain ⟨d,gd,sd,kd,ed⟩ := diagramClasses H G present
  obtain ⟨q,gq,iq,sq,eq⟩ := quotientIdentification H G present hD gd sd kd
  obtain ⟨F₀,gF,eF⟩ := readFamily (θ := θ) (K := K) H gq
  obtain ⟨_,j,_,m',gj,_,image,agree⟩ :=
    positive F₀ ⟨gF,fun i f fi => readerGraph H gq ((eF i f).mp fi).2⟩
  obtain ⟨h,gh,eh⟩ := chain H image.1 gq
  obtain ⟨m,gm,em⟩ := descend H ⟨D,fun _ => Iff.rfl⟩ gq sq gh (by
    rintro A B ⟨x,ax,bx⟩
    cases iq A B x ax bx
    obtain ⟨b,ab⟩ := total gh (typed gq ax).1
    exact ⟨b,ab,ab⟩)
  have read {x b : V} (xb : val m x b) :
      ∃ A C, val q A x ∧ val m' A C ∧ val q C b := by
    obtain ⟨A,ax,ab⟩ := (em x b).mp xb
    obtain ⟨C,ac,cb⟩ := (eh A b).mp ab
    exact ⟨A,C,ax,ac,cb⟩
  have carrier : el D = row Q a := funext fun x => propext (hD x)
  refine ⟨j,m,gj,carrier ▸ gm,?_,?_⟩
  · intro x y b xb yb
    obtain ⟨A,C,ax,ac,cb⟩ := read xb
    obtain ⟨B,E,by',be,eb⟩ := read yb
    cases iq C E b cb eb
    cases image.2.1 A B C ac be
    exact unique gq ax by'
  intro i r x y b c ir xb yc same
  obtain ⟨A,C,ax,ac,cb⟩ := read xb
  obtain ⟨B,E,by',be,ec⟩ := read yc
  obtain ⟨u,ua,ux⟩ := (eq A x).mp ax
  obtain ⟨v,vb,vy⟩ := (eq B y).mp by'
  obtain ⟨it,ra⟩ := typed gj ir
  obtain ⟨f,fi⟩ := total gF it
  obtain ⟨_,rf,sy,tr'⟩ := leg.2.1 i it
  apply (readerKernel H gq ((eF i f).mp fi).2 cb ec
    (fun z hz => rf z ((hD z).mp hz)) sy tr').mp
  exact agree u v A B C E i f r (typed gd ua).1 (typed gd vb).1
    (ed u A ua) (ed v B vb) ac be fi ir ((present.agree r ra u v x y ux vy).mpr same)

#print axioms positivePullback

end IU4102.Native
