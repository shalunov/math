import IU4102InitialTriple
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

def SlotDatum (D k h b v : V) : Prop :=
  ∃ m, val h m b ∧ rel D k m v

def slotDatumF (D k h b v : Nat) : F :=
  ex (both (valF (h+1) 0 (b+1)) (relF (D+1) (k+1) 0 (v+1)))

theorem slotDatumS (s : Nat → V) (D k h b v : Nat) :
    sat (slotDatumF D k h b v) s ↔
      SlotDatum (s D) (s k) (s h) (s b) (s v) := by
  simp only [slotDatumF,SlotDatum,exS,andS,valS,relS,push]

def TripleDatum (k D₀ D₁ D₂ h₀ h₁ f b v : V) : Prop :=
  SlotDatum D₀ k h₀ b v ∨ SlotDatum D₁ k h₁ b v ∨ SlotDatum D₂ k f b v

def tripleDatumF (k D₀ D₁ D₂ h₀ h₁ f b v : Nat) : F :=
  alt (slotDatumF D₀ k h₀ b v) (alt (slotDatumF D₁ k h₁ b v) (slotDatumF D₂ k f b v))

theorem tripleDatumS (s : Nat → V) (k D₀ D₁ D₂ h₀ h₁ f b v : Nat) :
    sat (tripleDatumF k D₀ D₁ D₂ h₀ h₁ f b v) s ↔
      TripleDatum (s k) (s D₀) (s D₁) (s D₂) (s h₀) (s h₁) (s f) (s b) (s v) := by
  simp only [tripleDatumF,TripleDatum,orS,slotDatumS]

theorem SlotDatum.single (raw : RawAddressData w a D) (ih : inj h)
    (l : SlotDatum D k h b v) (r' : SlotDatum D k h b u) : v = u := by
  obtain ⟨m,mb,S,ds,mv⟩ := l
  obtain ⟨n,nb,nu⟩ := r'
  have eq := ih m n b mb nb
  subst n
  exact unique (raw.roster ds) mv ((raw.readCell ds).mp nu)

theorem SlotDatum.together (raw : RawAddressData w a D₂)
    (wing : WingLabels w c₀ c₁ f g h) (fi : inj f) (fg : ApartRows f g)
    (seed : SharedData D D₂ k c₀ c₁)
    (l : SlotDatum D k h b v) (r' : SlotDatum D₂ k f b u) : v = u := by
  obtain ⟨m,mb,mv⟩ := l
  obtain ⟨n,nb,S,ds,nu⟩ := r'
  have sh := (wing.exact fi fg mb nb).mp rfl
  exact unique (raw.roster ds) ((raw.readCell ds).mp ((seed m n sh v).mp mv)) nu

theorem SlotDatum.shape (raw : RawAddressData w a D) (d' : SlotDatum D k h b v) :
    CellShape w k v := by
  obtain ⟨_,_,_,ds,mv⟩ := d'
  exact (typed (raw.roster ds) mv).2

theorem ThreeCharts.functional (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂)
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f g₀ g₁ h₀ h₁ u₀ u₁ u₂) (b : V) :
    (∀ v, TripleDatum k D₀ D₁ D₂ h₀ h₁ f b v → CellShape w k v) ∧
    ∀ u v, TripleDatum k D₀ D₁ D₂ h₀ h₁ f b u → TripleDatum k D₀ D₁ D₂ h₀ h₁ f b v → u = v := by
  have l := ch.left.base
  have r' := ch.right.base
  have m := ch.mid.base
  have lab := ch.labels
  have col := lab.colours
  have dis {u v : V} (p : SlotDatum D₀ k h₀ b u) (q : SlotDatum D₁ k h₁ b v) : u = v := by
    obtain ⟨i,ib,_⟩ := p
    obtain ⟨j,jb,_⟩ := q
    exact (lab.disjoint i j b ib jb).elim
  constructor
  · rintro v (h|h|h)
    · exact h.shape l
    · exact h.shape r'
    · exact h.shape m
  rintro u v (x|x|x) (y|y|y)
  · exact x.single l lab.left.inject y
  · exact dis x y
  · exact x.together m lab.left col.i₀ col.sep₀₁ seed.left.2.1 y
  · exact (dis y x).symm
  · exact x.single r' lab.right.inject y
  · exact x.together m lab.right col.i₀ col.sep₀₂ seed.right.2.1 y
  · exact (y.together m lab.left col.i₀ col.sep₀₁ seed.left.2.1 x).symm
  · exact (y.together m lab.right col.i₀ col.sep₀₂ seed.right.2.1 x).symm
  · exact x.single m col.i₀ y


end IU4102.Native
