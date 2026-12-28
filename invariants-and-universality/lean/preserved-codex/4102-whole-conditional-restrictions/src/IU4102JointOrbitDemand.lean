import IU4102JointFiniteLabels
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}

variable {P' : V}

def OrbitDemand (w I z o J D n x : V) : Prop :=
  maps x w w ∧ ∀ t f, RelabelRequest w I z o J n t f →
    ∃ y, ReadCoordinates w f x y ∧ row D t y

def orbitDemandF (w I z o J D n x : Nat) : F :=
  both (mapsF x w w) (.all (.all
    (.imp (relabelRequestF (w+2) (I+2) (z+2) (o+2) (J+2) (n+2) 1 0)
      (ex (both (readCoordinatesF (w+3) 1 (x+3) 0) (rowF (D+3) 2 0))))))

theorem orbitDemandS (ρ : Nat → V) (w I z o J D n x : Nat) :
    sat (orbitDemandF w I z o J D n x) ρ ↔
      OrbitDemand (ρ w) (ρ I) (ρ z) (ρ o) (ρ J) (ρ D) (ρ n) (ρ x) := by
  simp only [orbitDemandF,OrbitDemand,andS,mapsS,relabelRequestS,sat,exS,readCoordinatesS,rowS,push]

theorem RelabelRequest.projection (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (nw : n ∈ w) (req : RelabelRequest w I z o J n t f) :
    t ∈ w ∧ ∃ p, OpenParam w p ∧ ∀ x y, val p x y ↔ maps x w w ∧ ReadCoordinates w f x y := by
  obtain ⟨d,h,π,dt,_,ph,pf⟩ := req
  obtain ⟨g,pg,ig⟩ := digitMotion H hw num ph.1
  cases graphValUnique H pf.1 pg.1 (fun i j => (pf.2 i j).trans (pg.2 i j).symm)
  obtain ⟨a,b,_,bw,ab⟩ := num.decode _ nw
  obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ dt ab
  exact ⟨bw,coordinateProjection H hw pf.1 ig⟩

theorem orbitDense (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (ji : inj J) (tests : RealTests w D) (nw : n ∈ w)
    (test : ∀ x, x ∈ A ↔ OrbitDemand w I z o J D n x) : RealOpen w A ∧ RealDense w A := by
  constructor
  · intro x xa
    obtain ⟨gx,pull⟩ := (test _).mp xa
    by_cases yes : ∃ t f, RelabelRequest w I z o J n t f
    · obtain ⟨t,f,req⟩ := yes
      obtain ⟨_,p,op,read⟩ := req.projection H hw num nw
      obtain ⟨y,xy,yt⟩ := pull t f req
      obtain ⟨d,dw,follow⟩ := op.pullOpen tests ((read x y).mpr ⟨gx,xy⟩) yt
      refine ⟨d,dw,?_⟩
      intro r gr same
      obtain ⟨s,rs⟩ := total op.fn gr
      refine (test r).mpr ⟨gr,?_⟩
      intro u g req'
      obtain ⟨rfl,rfl⟩ := req.uniqueAt H num ji req'
      exact ⟨s,((read _ _).mp rs).2,follow _ _ rs same⟩
    obtain ⟨d,dw,_⟩ := hw.1.1
    exact ⟨d,dw,fun r gr _ => (test _).mpr
      ⟨gr,fun u g req => (yes ⟨u,g,req⟩).elim⟩⟩
  intro x d gx dw
  by_cases yes : ∃ t f, RelabelRequest w I z o J n t f
  · obtain ⟨t,f,req⟩ := yes
    obtain ⟨tw,p,op,read⟩ := req.projection H hw num nw
    obtain ⟨r,s,rs,eq,hit⟩ := op.pullDense tests tw gx dw
    have gr := (typed op.fn rs).1
    refine ⟨r,gr,eq,(test _).mpr ⟨gr,?_⟩⟩
    intro u g req'
    obtain ⟨rfl,rfl⟩ := req.uniqueAt H num ji req'
    exact ⟨s,((read _ _).mp rs).2,hit⟩
  exact ⟨x,gx,fun _ _ _ => Iff.rfl,(test _).mpr ⟨gx,fun u g req => (yes ⟨u,g,req⟩).elim⟩⟩


end IU4102.Native
