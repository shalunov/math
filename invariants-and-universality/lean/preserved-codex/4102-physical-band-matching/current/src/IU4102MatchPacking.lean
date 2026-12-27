import IU4102MatchLocks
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


def mirrorsF (U R : Nat) : F :=
  .all (.all (.all (iffF (relF (R+3) 2 1 0) (relF (U+3) 2 0 1))))

theorem mirrorsS (s : Nat → V) (U R : Nat) :
    sat (mirrorsF U R) s ↔ Mirrors (s U) (s R) := by
  simp only [mirrorsF,Mirrors,sat,iffS,relS,push]

def treeFitF (w a L W U : Nat) : F :=
  both (actBankF w a U) (bankParentLawF w a L W U)

theorem treeFitS (s : Nat → V) (w a L W U : Nat) :
    sat (treeFitF w a L W U) s ↔ TreeAction (s w) (s a) (s L) (s W) (s U) := by
  simp only [treeFitF,andS,actBankS,bankParentLawS]
  exact ⟨fun ⟨g,p⟩ => ⟨⟨g⟩,p⟩,fun act => ⟨act.family,act.parent⟩⟩

def ActionPair (w N u v U b : V) : Prop :=
  ∃ R x y, val u b x ∧
    val v b y ∧
    Mirrors U R ∧
    Tape w N U x ∧
    Tape w N R y

def actionPairF (w N u v U b : Nat) : F :=
  (ex (ex (ex (both (valF (u+3) (b+3) 1)
    (both (valF (v+3) (b+3) 0)
    (both (mirrorsF (U+3) 2)
    (both (tapeF (w+3) (N+3) (U+3) 1)
    (tapeF (w+3) (N+3) 2 0))))))))

theorem actionPairS (ρ : Nat → V) (w N u v U b : Nat) :
    sat (actionPairF w N u v U b) ρ ↔ ActionPair (ρ w) (ρ N) (ρ u) (ρ v) (ρ U) (ρ b) := by
  simp only [actionPairF,ActionPair,exS,andS,valS,mirrorsS,tapeS,push]


def PackedSide (w a L W N u v D Y b : V) : Prop :=
  ∃ U, TreeAction w a L W U ∧
    ActionPair w N u v U b ∧
    MovedDiagram w a L W U D Y

def packedSideF (w a L W N u v D Y b : Nat) : F :=
  (ex (both (treeFitF (w+1) (a+1) (L+1) (W+1) 0)
    (both (actionPairF (w+1) (N+1) (u+1) (v+1) 0 (b+1))
    (movedDiagramF (w+1) (a+1) (L+1) (W+1) 0 (D+1) (Y+1)))))

theorem packedSideS (ρ : Nat → V) (w a L W N u v D Y b : Nat) :
    sat (packedSideF w a L W N u v D Y b) ρ ↔ PackedSide (ρ w) (ρ a) (ρ L) (ρ W) (ρ N) (ρ u) (ρ v) (ρ D) (ρ Y) (ρ b) := by
  simp only [packedSideF,PackedSide,exS,andS,treeFitS,actionPairS,movedDiagramS,push]


def PackedPair (w a L W N u v p₄ p₅ D₀ D₁ r : V) : Prop :=
  ∃ s t b c Y Z, val u r s ∧
    val v r t ∧
    val u t b ∧
    val v t c ∧
    val p₄ s Y ∧
    val p₅ s Z ∧
    PackedSide w a L W N u v D₀ Y b ∧
    PackedSide w a L W N u v D₁ Z c

def packedPairF (w a L W N u v p₄ p₅ D₀ D₁ r : Nat) : F :=
  (ex (ex (ex (ex (ex (ex (both (valF (u+6) (r+6) 5)
    (both (valF (v+6) (r+6) 4)
    (both (valF (u+6) 4 3)
    (both (valF (v+6) 4 2)
    (both (valF (p₄+6) 5 1)
    (both (valF (p₅+6) 5 0)
    (both (packedSideF (w+6) (a+6) (L+6) (W+6) (N+6) (u+6) (v+6) (D₀+6) 1 3)
    (packedSideF (w+6) (a+6) (L+6) (W+6) (N+6) (u+6) (v+6) (D₁+6) 0 2))))))))))))))

theorem packedPairS (ρ : Nat → V) (w a L W N u v p₄ p₅ D₀ D₁ r : Nat) :
    sat (packedPairF w a L W N u v p₄ p₅ D₀ D₁ r) ρ ↔ PackedPair (ρ w) (ρ a) (ρ L) (ρ W) (ρ N) (ρ u) (ρ v) (ρ p₄) (ρ p₅) (ρ D₀) (ρ D₁) (ρ r) := by
  simp only [packedPairF,PackedPair,exS,andS,valS,packedSideS,push]


theorem packSpace (H : ZF V) (w a L W N u v p₄ p₅ D₀ D₁ : V) :
    ∃ P : V, ∀ r, r ∈ P ↔ maps r w w ∧ PackedPair w a L W N u v p₄ p₅ D₀ D₁ r := by
  obtain ⟨R,rs⟩ := graphSpace H w w
  obtain ⟨P,read⟩ := sep H R (PackedPair w a L W N u v p₄ p₅ D₀ D₁)
    (packedPairF 1 2 3 4 5 6 7 8 9 10 11 0)
    (push w (push a (push L (push W (push N (push u (push v (push p₄ (push p₅
      (push D₀ (fun _ => D₁)))))))))))
    (by intro; simp only [packedPairS,push])
  exact ⟨P,fun r => (read _).trans (and_congr (rs r) Iff.rfl)⟩


end IU4102.Native
