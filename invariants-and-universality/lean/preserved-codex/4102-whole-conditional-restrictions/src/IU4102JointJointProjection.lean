import IU4102JointAlignedSections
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

def Spread (w u P : V) : Prop :=
  ∀ x y k, x ∈ P → val u x y → k ∈ w → ∃ l, l ∈ w ∧
    ∀ y', maps y' w w → SameWord y y' l → ∃ x', x' ∈ P ∧ val u x' y' ∧ SameWord x x' k

def ClosedCodes (w P : V) : Prop :=
  (∀ x, x ∈ P → maps x w w) ∧ ∀ x, maps x w w →
    (∀ d, d ∈ w → ∃ y, y ∈ P ∧ SameWord y x d) → x ∈ P

theorem Spread.project (H : ZF V) (hw : omega w)
    (closed : ClosedCodes w P) (live : ∃ x, x ∈ P)
    (op : OpenParam w u) (spread : Spread w u P)
    (glob : graph g (RealStream w) (RealStream w))
    (run : ∀ r y, val g r y ↔ maps r w w ∧ GreedyRun w P r y) :
    ∃ f, OpenParam w f ∧ ∀ r y, val f r y ↔ ∃ x, val g r x ∧ val u x y := by
  obtain ⟨Q,rs⟩ := graphSpace H w w
  have ch : RawChart w Q u u := by
    have eq : RealStream w = el Q := funext fun x => propext (rs x).symm
    have f : graph u (RealStream w) (el Q) := by rw [← eq]; exact op.fn
    exact ⟨f,f⟩
  obtain ⟨A,_,proj⟩ := projectChart H ch glob
  have ga : graph A (RealStream w) (RealStream w) := by
    have eq : RealStream w = el Q := funext fun x => propext (rs x).symm
    have f := proj.chart.1
    rw [← eq] at f
    exact f
  have read (r y : V) : val A r y ↔ ∃ x, val g r x ∧ val u x y := by
    constructor
    · intro ry
      obtain ⟨x,rx⟩ := total glob (typed proj.chart.1 ry).1
      exact ⟨x,rx,(proj.fst _ _ _ rx).mp ry⟩
    rintro ⟨x,rx,xy⟩
    exact (proj.fst _ _ _ rx).mpr xy
  refine ⟨A,⟨ga,?_,?_⟩,read⟩
  · intro r y k ry kw
    obtain ⟨x,rx,xy⟩ := (read r y).mp ry
    obtain ⟨l,lw,agree⟩ := op.continuous _ _ _ xy kw
    refine ⟨l,lw,fun r' y' pr word => ?_⟩
    obtain ⟨x',rx',xy'⟩ := (read _ _).mp pr
    exact agree _ _ xy' (((run _ _).mp rx).2.causal H hw (typed glob rx).1
      ((run _ _).mp rx').2 lw word)
  intro r y k ry kw
  obtain ⟨x,rx,xy⟩ := (read r y).mp ry
  have old := ((run _ _).mp rx).2
  have xp := closed.2 x (typed glob rx).2 (old.approx H hw closed.1 live)
  obtain ⟨l,lw,get⟩ := spread x y k xp xy kw
  refine ⟨l,lw,fun y' gy same => ?_⟩
  obtain ⟨x',xp',xy',word⟩ := get y' gy same
  obtain ⟨r',gr',wr,got⟩ := old.follow H hw (typed glob rx).1 (closed.1 x' xp') xp' kw word
  exact ⟨r',(read _ _).mpr ⟨x',(run _ _).mpr ⟨gr',got⟩,xy'⟩,wr⟩

end IU4102.Native
