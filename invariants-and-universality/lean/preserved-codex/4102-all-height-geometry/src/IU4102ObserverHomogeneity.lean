import IU4102ObserverWindows
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A U X E R a C g f t B Y Z F₀ θ I o : V}

/-- One actual pair fixes all equality bits on the reparametrized
comeager domain, independently of the length of the internal list. -/
def ConstantWindow (w X F₀ t p q : V) : Prop :=
  ∃ g S u v, OpenParam w g ∧ RealTests w S ∧ u ∈ X ∧ v ∈ X ∧
    (∃ r, maps r w w ∧ Passes w S r) ∧
    ∀ r y i f m n, Passes w S r → val g r y → val F₀ i f → val p y m → val q y n →
      (Observed t f m n ↔ Observed t f u v)

theorem orderedPairWindow (H : ZF V) (hw : omega w) (ad : AD w)
    (oθ : ord θ) (ls : MapList X R a θ F₀)
    (c : graph t (el X) (cls (el X) (meet R a)))
    (ker : ∀ x y, x ∈ X → y ∈ X → (kernel t x y ↔ meet R a x y))
    (ch : RawChart w X p q) (reindex : JointReindexing w R a p q) :
    ConstantWindow w X F₀ t p q := by
  obtain ⟨u,v,prod⟩ := actualStreamProduct H hw ad
  obtain ⟨A,B,first⟩ := projectChart H ch prod.fst
  obtain ⟨C,D,second⟩ := projectChart H ch prod.snd
  obtain ⟨x,k,gx,kw,run⟩ := observerExchange H hw ad oθ ls c ker first.chart second.chart
  obtain ⟨g,h,f,d,og,oh,of',od,fl,dl,swap,pack⟩ :=
    prod.windows H hw reindex first second gx kw
  obtain ⟨T,gT,_,same⟩ := run f d of' od fl dl swap
  obtain ⟨J,gJ,fiber⟩ := prod.sections H hw ad gT
  obtain ⟨a,ga,pass⟩ := passRealTests H hw ad gJ
  obtain ⟨S,gS,good⟩ := fiber a ga pass
  obtain ⟨m,am⟩ := total og.fn ga
  obtain ⟨l,ml⟩ := total ch.1 (typed og.fn am).2
  obtain ⟨b,mb⟩ := total ch.2 (typed og.fn am).2
  refine ⟨h,S,l,b,oh,gS,(typed ch.1 ml).2,(typed ch.2 mb).2,passRealTests H hw ad gS,?_⟩
  intro r y i e j n sr ry ie yj yn
  obtain ⟨s,sa,sr'⟩ := prod.pair a r ga (typed oh.fn ry).1
  obtain ⟨z,zm,zy⟩ := prod.pair m y (typed og.fn am).2 (typed oh.fn ry).2
  have st := (good s r sa sr').mp sr
  have sz := pack s a r m y z sa sr' am ry zm zy
  exact (same s z st sz i e l b j n ie ((first.fst z m l zm).mpr ml)
    ((first.snd z m b zm).mpr mb) ((second.fst z y j zy).mpr yj)
    ((second.snd z y n zy).mpr yn)).symm

theorem FixedDiagram.observerWindows (H : ZF V)
    {L Q W P G K M F' O : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) :
    ∃ t, graph t (el X) (cls (el X) (meet R a)) ∧
      (∀ x D, val t x D → rawClass X R a x D) ∧
      ∀ θ F₀, ord θ → MapList X R a θ F₀ →
        ∀ p q', RawChart w X p q' → JointReindexing w R a p q' →
          ConstantWindow w X F₀ t p q' := by
  have eq := h.equivalence (u := a) (D := X) (fun _ z => z) (fun _ z => z)
  obtain ⟨t,gt,_,ker,read⟩ := classGraph H eq.1 eq.2.1 eq.2.2
  exact ⟨t,gt,read,fun _ _ oθ ls _ _ ch re => orderedPairWindow H hw ad oθ ls gt ker ch re⟩


end IU4102.Native
