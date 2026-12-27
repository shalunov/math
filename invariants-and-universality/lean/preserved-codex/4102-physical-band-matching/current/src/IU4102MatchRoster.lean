import IU4102MatchOmit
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

def AvoidRoster (w k F₀ Y : V) : Prop :=
  ∀ t m x, t ∈ w → val F₀ m x → ∃ y, rel Y k t y ∧ DiffersAt w k y x

def OmissionTest (w k V₀ F₀ T : V) : Prop :=
  RealTests w T ∧ ∀ r Y, val V₀ r Y → (Passes w T r ↔ AvoidRoster w k F₀ Y)

def SlotOpenness (w k V₀ : V) : Prop :=
  ∀ t x A, t ∈ w →
    (∀ r, r ∈ A ↔ maps r w w ∧ AvoidsSlot w V₀ k t x r) →
    RealOpen w A ∧ RealDense w A

def DemandSlot (w I z o k V₀ F₀ b A : V) : Prop :=
  ∃ t m x, PairNumber I z o b t m ∧ val F₀ m x ∧
    ∀ r, r ∈ A ↔ maps r w w ∧ AvoidsSlot w V₀ k t x r

def demandSlotF : F :=
  ex (ex (ex (both (rosterNumberF 6 7 8 4 2 1) (both (valF 11 1 0)
    (.all (iffF (.mem 0 4) (both (mapsF 0 6 6)
      (ex (ex (both (valF 13 2 1) (both (relF 1 12 5 0)
        (ex (both (.mem 0 9) (.imp (iffF (columnZeroF 13 1 0) (columnZeroF 13 4 0)) .bot))))))))))))))

theorem SlotOpenness.enumerate (H : ZF V) (num : PairNumbering w I z o)
    (fn : graph V₀ (RealStream w) (el X)) (slots : SlotOpenness w k V₀)
    (list : fam F₀ (el w)) :
    ∃ T, OmissionTest w k V₀ F₀ T := by
  obtain ⟨T,tests,lookup⟩ := codedGraph (A := el w)
    (T := fun U => (∀ r, r ∈ U → maps r w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (DemandSlot w I z o k V₀ F₀) demandSlotF
    (push w (push I (push z (push o (push k (push V₀ fun _ => F₀))))))
    (by intros; simp only [demandSlotF,DemandSlot,AvoidsSlot,DiffersAt,exS,andS,
      valS,relS,sat,iffS,columnZeroS,mapsS,rosterNumberS,Not,push])
    (by
      intro b bw
      obtain ⟨t,m,tw,mw,number⟩ := num.decode _ bw
      obtain ⟨x,mx⟩ := total list mw
      obtain ⟨A,eq⟩ := avoidSet H w V₀ k t x
      refine ⟨A,⟨fun r ra => ((eq r).mp ra).1,slots _ _ _ tw eq⟩,?_⟩
      intro B
      constructor
      · rintro ⟨t',m',x',num',mx',read⟩
        obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ number num'
        cases unique list mx mx'
        exact ext H fun r => (read r).trans (eq r).symm
      rintro rfl
      exact ⟨t,m,x,number,mx,eq⟩)
  refine ⟨T,tests,?_⟩
  intro r Y ry
  constructor
  · intro pass t m x tw mx
    obtain ⟨b,bw,num'⟩ := num.encode _ _ tw (typed list mx).1
    obtain ⟨A,ba,ra⟩ := pass _ bw
    obtain ⟨_,t',m',x',num'',mx',read⟩ := (lookup _ _).mp ba
    obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ num' num''
    cases unique list mx mx'
    obtain ⟨_,Y',y,ry',ty',ne⟩ := (read r).mp ra
    cases unique fn ry ry'
    exact ⟨y,ty',ne⟩
  intro ok b bw
  obtain ⟨t,m,tw,mw,number⟩ := num.decode _ bw
  obtain ⟨x,mx⟩ := total list mw
  obtain ⟨y,ty',ne⟩ := ok t m x tw mx
  obtain ⟨A,read⟩ := avoidSet H w V₀ k t x
  exact ⟨A,(lookup _ _).mpr ⟨bw,t,m,x,number,mx,read⟩,
    (read r).mpr ⟨(typed fn ry).1,Y,y,ry,ty',ne⟩⟩

end IU4102.Native
