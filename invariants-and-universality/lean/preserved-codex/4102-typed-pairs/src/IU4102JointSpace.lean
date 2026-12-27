import IU4102InternalBanks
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

def JointLaws (k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁ : V) : Prop :=
  BankBelow U₀ U₁ k ∧
    Respects k U₀ U₁ (SharedIndex c₀ c₁) ∧
    Respects k U₀ U₀ (SharedIndex c₀ c₀) ∧
    Respects k U₁ U₁ (SharedIndex c₁ c₁) ∧
    Respects i U₀ U₀ (InGroup p₀) ∧
    Respects i U₁ U₁ (InGroup p₁) ∧
    Respects i U₀ U₁ (MemberPair p₀ p₁ q₀ q₁) ∧
    Respects i U₀ U₀ (MemberPair p₀ p₀ q₀ q₀) ∧
    Respects i U₁ U₁ (MemberPair p₁ p₁ q₁ q₁) ∧
    Respects j U₀ U₀ (InGroup e₀) ∧
    Respects j U₁ U₁ (InGroup e₁)

def jointLawsF (k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁ : Nat) : F :=
  both (bankBelowF U₀ U₁ k) <|
    both (respectSharedIndexF k U₀ U₁ c₀ c₁) <|
    both (respectSharedIndexF k U₀ U₀ c₀ c₀) <|
    both (respectSharedIndexF k U₁ U₁ c₁ c₁) <|
    both (respectInGroupF i U₀ U₀ p₀) <|
    both (respectInGroupF i U₁ U₁ p₁) <|
    both (respectMemberPairF i U₀ U₁ p₀ p₁ q₀ q₁) <|
    both (respectMemberPairF i U₀ U₀ p₀ p₀ q₀ q₀) <|
    both (respectMemberPairF i U₁ U₁ p₁ p₁ q₁ q₁) <|
    both (respectInGroupF j U₀ U₀ e₀) <|
    respectInGroupF j U₁ U₁ e₁

theorem jointLawsS (s : Nat → V) (k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁ : Nat) :
    sat (jointLawsF k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁) s ↔
      JointLaws (s k) (s i) (s j) (s c₀) (s c₁) (s p₀) (s p₁) (s q₀) (s q₁) (s e₀) (s e₁) (s U₀) (s U₁) := by
  simp only [jointLawsF,JointLaws,andS,bankBelowS,respectSharedIndexS,respectInGroupS,respectMemberPairS]


theorem jointSpace (H : ZF V) (w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : V) :
    ∃ Z, (∀ z, z ∈ Z → ∃ U₀ U₁, pair z U₀ U₁) ∧
      ∀ U₀ U₁, val Z U₀ U₁ ↔ JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁ := by
  obtain ⟨Y,banks⟩ := bankSpace H w a L W
  obtain ⟨Z,entries,read⟩ := rawPairSpace H Y (JointLaws k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁)
    (jointLawsF 4 5 6 7 8 9 10 11 12 13 14 1 0)
    (push k (push i (push j (push c₀ (push c₁ (push p₀ (push p₁ (push q₀ (push q₁ (push e₀ (fun _ => e₁))))))))))) (by intros; simp only [jointLawsS,push])
  refine ⟨Z,entries,fun U₀ U₁ => (read U₀ U₁).trans ?_⟩
  constructor
  · rintro ⟨l,r,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩
    exact ⟨(banks U₀).mp l,(banks U₁).mp r,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩
  · intro joint
    exact ⟨(banks U₀).mpr joint.left,(banks U₁).mpr joint.right,
      joint.prefixBank,joint.common,joint.common₀,joint.common₁,joint.group₀,joint.group₁,
      joint.members,joint.members₀,joint.members₁,joint.extra₀,joint.extra₁⟩

theorem identityAction (H : ZF V) (w a L W : V) :
    ∃ U, TreeAction w a L W U ∧ ∀ i k l, rel U i k l → k = l := by
  obtain ⟨f,gf,eq⟩ := idGraph (A := el w) (B := el w) H ⟨w,fun _ => Iff.rfl⟩ (fun _ h' => h')
  have injf : inj f := fun k l m km lm => ((eq k m).mp km).2.symm.trans ((eq l m).mp lm).2
  have onf : onto f (el w) := fun k kw => ⟨k,(eq k k).mpr ⟨kw,rfl⟩⟩
  obtain ⟨U,gu,read⟩ := constantGraph (A := el a) (B := SlotPermutation w) H
    ⟨a,fun _ => Iff.rfl⟩ (show SlotPermutation w f from ⟨gf,injf,onf⟩)
  have fixed (i k l : V) (kl : rel U i k l) : k = l := by
    obtain ⟨g,ig,kl⟩ := kl
    exact ((eq k l).mp (((read i g).mp ig).2 ▸ kl)).2.symm
  refine ⟨U,⟨⟨gu⟩,?_⟩,fixed⟩
  intro i j k l m n kl mn
  rw [fixed i k l kl,fixed j m n mn]

theorem jointIdentity (H : ZF V) (w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : V) :
    ∃ U, JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U U := by
  obtain ⟨U,hU,eq⟩ := identityAction H w a L W
  have same (b : V) (p : V → V → Prop) : Respects b U U p := by
    intro m n r b' mn rb
    rw [eq b m n mn,eq b r b' rb]
  exact ⟨U,hU,hU,fun _ _ _ _ => Iff.rfl,same _ _,same _ _,same _ _,same _ _,same _ _,same _ _,
    same _ _,same _ _,same _ _,same _ _⟩


end IU4102.Native
