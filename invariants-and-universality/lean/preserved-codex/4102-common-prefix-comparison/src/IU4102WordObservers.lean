import IU4102ForcedVectors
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

def WindowDecision (w x k : V) (p : V → Prop) : Prop :=
  HoldsOn w x k p ∨ HoldsOn w x k (fun y => ¬ p y)

theorem WindowDecision.narrow {p : V → Prop} (test : WindowDecision w x k p)
    (pre : SameWord x y k) (le' : sub k l) : WindowDecision w y l p :=
  test.imp (fun b => b.narrow pre le') (fun b => b.narrow pre le')

theorem WindowDecision.constant (H : ZF V) (hw : omega w) (ad : AD w)
    {p : V → Prop} (test : WindowDecision w x k p) (gx : maps x w w) (kw : k ∈ w) :
    HoldsOn w x k (fun y => (p y ↔ HoldsOn w x k p)) := by
  rcases test with pos|neg
  · obtain ⟨D,gD,read⟩ := pos
    exact ⟨D,gD,fun y gy eq ok => iff_of_true (read y gy eq ok) ⟨D,gD,read⟩⟩
  have no (pos : HoldsOn w x k p) : False := by
    obtain ⟨_,_,_,p',n⟩ := (pos.combine H hw neg).realize H hw ad gx kw
    exact n p'
  obtain ⟨D,gD,read⟩ := neg
  exact ⟨D,gD,fun y gy eq ok => iff_of_false (read y gy eq ok) no⟩

theorem refineDecision (H : ZF V) (hw : omega w) (ad : AD w)
    (gx : maps x w w) (kw : k ∈ w) {p : V → Prop} (A : V)
    (read : ∀ y, maps y w w → (y ∈ A ↔ p y)) :
    ∃ y l, maps y w w ∧ l ∈ w ∧ SameWord x y k ∧ sub k l ∧ WindowDecision w y l p := by
  obtain ⟨y,l,gy,lw,word,kl,pos|neg⟩ := wordDecision H hw ad gx kw A
  · obtain ⟨D,gD,test⟩ := pos
    exact ⟨y,l,gy,lw,word,kl,.inl ⟨D,gD,fun r gr eq ok =>
      (read r gr).mp (test r gr eq ok)⟩⟩
  obtain ⟨D,gD,test⟩ := neg
  exact ⟨y,l,gy,lw,word,kl,.inr ⟨D,gD,fun r gr eq ok yes =>
    test r gr eq ok ((read r gr).mpr yes)⟩⟩

theorem bitDecision (H : ZF V) (hw : omega w) (ad : AD w)
    (gx : maps x w w) (kw : k ∈ w) (F₀ t p q i : V) :
    ∃ y l, maps y w w ∧ l ∈ w ∧ SameWord x y k ∧ sub k l ∧
      WindowDecision w y l (fun b => ChartBit F₀ t p q b i) := by
  obtain ⟨X,hX⟩ := graphSpace H w w
  obtain ⟨A,e⟩ := sep H X (fun b => ChartBit F₀ t p q b i) (chartBitF 1 2 3 4 0 5)
    (push F₀ (push t (push p (push q fun _ => i)))) (by intro; simp only [chartBitS,push])
  exact refineDecision H hw ad gx kw A fun b gb =>
    (e b).trans (and_iff_right ((hX b).mpr gb))

def AnyHit (F₀ t p q U y : V) : Prop := ∃ i, i ∈ U ∧ ChartBit F₀ t p q y i

theorem groupDecision (H : ZF V) (hw : omega w) (ad : AD w)
    (gx : maps x w w) (kw : k ∈ w) (F₀ t p q U : V) :
    ∃ y l, maps y w w ∧ l ∈ w ∧ SameWord x y k ∧ sub k l ∧
      WindowDecision w y l (AnyHit F₀ t p q U) := by
  obtain ⟨X,hX⟩ := graphSpace H w w
  obtain ⟨A,e⟩ := sep H X (AnyHit F₀ t p q U) (ex (both (.mem 0 6) (chartBitF 2 3 4 5 1 0)))
    (push F₀ (push t (push p (push q fun _ => U))))
    (by intro; simp only [AnyHit,exS,andS,sat,chartBitS,push])
  exact refineDecision H hw ad gx kw A fun b gb =>
    (e b).trans (and_iff_right ((hX b).mpr gb))

theorem simultaneousAlternative (H : ZF V) (hw : omega w) (ad : AD w)
    (ls : MapList X R a θ F₀) (gt : graph t (el X) (cls (el X) (meet R a)))
    (l : graph u₀ (RealStream w) (el X)) (r' : graph u₁ (RealStream w) (el X))
    (m : graph u₂ (RealStream w) (el X)) (gx : maps x w w) (kw : k ∈ w) (U : V) :
    ∃ y l, maps y w w ∧ l ∈ w ∧ SameWord x y k ∧ sub k l ∧
      (HoldsOn w y l (AnyHit F₀ t u₀ u₁ U) ∨
        HoldsOn w y l (fun b => ∀ i, i ∈ U → ¬ ChartBit F₀ t u₀ u₁ b i ∧
          (¬ ChartBit F₀ t u₀ u₂ b i ∨ ¬ ChartBit F₀ t u₁ u₂ b i))) := by
  obtain ⟨y,b,gy,bw,pre,kb,pos|neg⟩ := groupDecision H hw ad gx kw F₀ t u₀ u₁ U
  · exact ⟨y,b,gy,bw,pre,kb,.inl pos⟩
  obtain ⟨D,gD,read⟩ := neg
  refine ⟨y,b,gy,bw,pre,kb,.inr ⟨D,gD,?_⟩⟩
  intro r gr eq ok i iu
  have no : ¬ ChartBit F₀ t u₀ u₁ r i := fun h' => read r gr eq ok ⟨i,iu,h'⟩
  refine ⟨no,?_⟩
  by_cases yes : ChartBit F₀ t u₀ u₂ r i
  · exact .inr fun h' => no ((observerTriangle ls gt l r' m gr i).1 yes h')
  exact .inl yes


end IU4102.Native
