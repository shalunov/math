import IU4102ObserverVectors
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A U X E R a C g f t B Y Z F₀ θ I o : V}

def ChartExchange (R a p q p' q' g h : V) : Prop :=
  ∀ r x y, val g r x → val h r y →
    RawMatch R a p p' x y ∧ RawMatch R a q q' x y ∧
    RawMatch R a p' p x y ∧ RawMatch R a q' q x y

def ObserverComparison (F₀ t p q p' q' x : V) : Prop :=
  ∀ i f u v u' v', val F₀ i f → val p x u → val q x v → val p' x u' → val q' x v' →
    (Observed t f u v ↔ Observed t f u' v')

/-- Two tests on raw pairs can be compared in one game for the full
ordinal list. The local map condition involves only top equivalence
of the raw outputs and the basic cylinders, independently of the list. -/
theorem observerExchange (H : ZF V) (hw : omega w) (ad : AD w)
    {p' q' : V} (oθ : ord θ) (ls : MapList X R a θ F₀)
    (c : graph t (el X) (cls (el X) (meet R a)))
    (ker : ∀ x y, x ∈ X → y ∈ X → (kernel t x y ↔ meet R a x y))
    (ch : RawChart w X p q) (ch' : RawChart w X p' q') :
    ∃ x k, maps x w w ∧ k ∈ w ∧
      ∀ g h, OpenParam w g → OpenParam w h → InsideWord g x k → InsideWord h x k →
        ChartExchange R a p q p' q' g h → ∃ T, RealTests w T ∧
          (∃ r, maps r w w ∧ Passes w T r) ∧
          ∀ r y, Passes w T r → val g r y → ObserverComparison F₀ t p q p' q' y := by
  obtain ⟨b,gb,eb⟩ := chartGraph H w θ F₀ t p q
  obtain ⟨d,gd,ed⟩ := chartGraph H w θ F₀ t p' q'
  obtain ⟨x,k,gx,kw,local'⟩ := lexLocal H hw ad oθ gb gd
  refine ⟨x,k,gx,kw,?_⟩
  intro g h gg gh gx' hx swap
  have ex : Exchanges b d g h := by
    intro r u v ru rv A B ua ub
    have gu := (typed gg.fn ru).2
    have gv := (typed gh.fn rv).2
    obtain ⟨m₁,m₂,m₃,m₄⟩ := swap r u v ru rv
    exact ⟨(eb v B).mpr ⟨gv,vectorTransport c ker ls ch' ch gu gv m₃ m₄ ((ed u B).mp ub).2⟩,
      (ed v A).mpr ⟨gv,vectorTransport c ker ls ch ch' gu gv m₁ m₂ ((eb u A).mp ua).2⟩⟩
  obtain ⟨T,gT,same⟩ := local' g h gg gh gx' hx ex
  refine ⟨T,gT,passRealTests H hw ad gT,?_⟩
  intro r y pass ry i f u v u' v' fi yu yv yu' yv'
  obtain ⟨A,ya⟩ := total gb (typed gg.fn ry).2
  obtain ⟨B,yb⟩ := total gd (typed gg.fn ry).2
  have eq := same r y A B pass ry ya yb
  subst B
  exact (vectorRead ls ch ((eb y A).mp ya).2 yu yv fi).symm.trans
    (vectorRead ls ch' ((ed y A).mp yb).2 yu' yv' fi)


end IU4102.Native
