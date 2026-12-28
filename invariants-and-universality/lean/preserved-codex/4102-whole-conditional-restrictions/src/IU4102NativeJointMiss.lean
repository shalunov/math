import IU4102ObserverDisagreement
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W X O R B E I z o N θ F₀ t T S p u v J k p₀ p₁ : V}

/-- All observers whose actual least cut is above this split miss on
one physical reparametrization/test domain. This does not intersect
the potentially uncountable observer list's individually chosen tests:
their all-coordinate constant window is fixed first. -/
def AllCutMisses (w F₀ t J k p₀ p₁ : V) : Prop :=
  ∃ g T, OpenParam w g ∧ RealTests w T ∧
    ∀ r y i f b x x', Passes w T r → val g r y →
      val F₀ i f → val J i b → k ∈ b → val p₀ y x → val p₁ y x' →
      ¬ Observed t f x x'

theorem ConstantWindow.allCutMisses {J : V} (H : ZF V) (hw : omega w) (ad : AD w)
    (ch : RawChart w X p₀ p₁)
    (cw : ConstantWindow w X F₀ t p₀ p₁)
    (witness : ∀ i f b, val F₀ i f → val J i b → k ∈ b →
      ∃ D, RealTests w D ∧ MissesThroughout w t f p₀ p₁ D) :
    AllCutMisses w F₀ t J k p₀ p₁ := by
  obtain ⟨g,A,x₀,x₁,hg,hA,_,_,_,colors⟩ := cw
  refine ⟨g,A,hg,hA,?_⟩
  intro r y i f b x y' hr ry fi ib kb px py hHit
  have h₀ := (colors r y i f x y' hr ry fi px py).mp hHit
  obtain ⟨D,hD,miss⟩ := witness i f b fi ib kb
  obtain ⟨U,hU,hpull⟩ := doubleTests H hw hD hg hg
  obtain ⟨R,hR,hpass⟩ := intersectTests H hw hA hU
  obtain ⟨s,hs,hRs⟩ := passRealTests H hw ad hR
  obtain ⟨q,sq⟩ := total hg.fn hs
  have hAll := (hpass s).mp hRs
  obtain ⟨v,pq⟩ := total ch.1 (typed hg.fn sq).2
  obtain ⟨v',qq⟩ := total ch.2 (typed hg.fn sq).2
  have hHit' := (colors s q i f v v' hAll.1 sq fi pq qq).mpr h₀
  exact miss q (typed hg.fn sq).2 (hpull s q q sq sq hAll.2).1 ⟨v,v',pq,qq,hHit'⟩

theorem ObserverDisagreement.oneWindowAllMisses (H : ZF V) (hw : omega w) (ad : AD w)
    (oθ : ord θ) (ls : MapList X R a θ F₀)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (ker : ∀ x y, x ∈ X → y ∈ X → (kernel t x y ↔ meet R a x y))
    (obs : ObserverDisagreement w a L W X O R B E I z o N θ F₀ t T S p u v J)
    (ka : k ∈ a)
    (act : ∀ S' g p₀ p₁, IndependentChart w X p u v S' g p₀ p₁ →
      (∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) →
      JointReindexing w R a p₀ p₁) :
    ∃ S' g p₀ p₁, (∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) ∧
      IndependentChart w X p u v S' g p₀ p₁ ∧
      AllCutMisses w F₀ t J k p₀ p₁ := by
  obtain ⟨S',g,p₀,p₁,mask,ind,_,_,tests⟩ := obs.split k ka
  have cw := orderedPairWindow H hw ad oθ ls gt ker ind.graphs (act _ _ _ _ ind mask)
  exact ⟨S',g,p₀,p₁,mask,ind,cw.allCutMisses H hw ad ind.graphs fun i f b fi ib kb => by
    obtain ⟨D,hD⟩ := tests i f b fi ib kb
    exact ⟨D,hD.tests,hD.independent⟩⟩

theorem ObserverDisagreement.actualOneWindowAllMisses {C E' Q P A G K M F' Y q : V}
    (H : ZF V) (hw : omega w) (ad : AD w) (ha : ord a)
    (data : FixedDiagram w a L C E' Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E' Q)
    (oθ : ord θ) (ls : MapList X R a θ F₀)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (obs : ObserverDisagreement w a L W X O R B E' I z o N θ F₀ t T S p u v J)
    (ka : k ∈ a) :
    ∃ S' g p₀ p₁, (∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) ∧
      IndependentChart w X p u v S' g p₀ p₁ ∧
      AllCutMisses w F₀ t J k p₀ p₁ := by
  obtain ⟨S',g,p₀,p₁,mask,ind,_,win,tests⟩ := obs.split k ka
  have eq := data.equivalence (u := a) (D := X) (fun _ v' => v') (fun _ v' => v')
  obtain ⟨c,gc,_,kc,ec⟩ := classGraph H eq.1 eq.2.1 eq.2.2
  have tc : t = c := by
    apply graphValUnique H gt gc
    intro x D
    constructor
    · intro xd
      obtain ⟨D',xd'⟩ := total gc (typed gt xd).1
      have h := ext H (fun y => (rt x D xd y).trans (ec x D' xd' y).symm)
      exact h.symm ▸ xd'
    · intro xd
      obtain ⟨D',xd'⟩ := total gt (typed gc xd).1
      have h := ext H (fun y => (rt x D' xd' y).trans (ec x D xd y).symm)
      exact h ▸ xd'
  have ker : ∀ x y, x ∈ X → y ∈ X → (kernel t x y ↔ meet R a x y) := tc.symm ▸ kc
  have cw := orderedPairWindow H hw ad oθ ls gt ker ind.graphs
    (data.jointOfIndexWindows H hw ha lad tw win)
  exact ⟨S',g,p₀,p₁,mask,ind,cw.allCutMisses H hw ad ind.graphs fun i f b fi ib kb => by
    obtain ⟨D,hD⟩ := tests i f b fi ib kb
    exact ⟨D,hD.tests,hD.independent⟩⟩

#print axioms ObserverDisagreement.actualOneWindowAllMisses
#print axioms ConstantWindow.allCutMisses
#print axioms ObserverDisagreement.oneWindowAllMisses
end IU4102.Native
