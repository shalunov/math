import IU4102MeetTrials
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

def TrialStream (w I z o x m f : V) : Prop :=
  maps f w w ∧ ∀ n v, val f n v ↔ n ∈ w ∧ TrialDigit w I z o x m n v

def trialStreamF (w I z o x m f : Nat) : F :=
  both (mapsF f w w) (.all (.all (iffF (valF (f+2) 1 0) (both (.mem 1 (w+2))
    (trialDigitF (w+2) (I+2) (z+2) (o+2) (x+2) (m+2) 1 0)))))

theorem trialStreamS (s : Nat → V) (w I z o x m f : Nat) :
    sat (trialStreamF w I z o x m f) s ↔
      TrialStream (s w) (s I) (s z) (s o) (s x) (s m) (s f) := by
  simp only [trialStreamF,TrialStream,andS,mapsS,sat,iffS,valS,trialDigitS,push]

def ZeroTrial (w I z o x m n : V) : Prop :=
  ∃ v, TrialDigit w I z o x m n v ∧ void v

def zeroTrialF (w I z o x m n : Nat) : F :=
  ex (both (trialDigitF (w+1) (I+1) (z+1) (o+1) (x+1) (m+1) (n+1) 0) (voidF 0))

theorem zeroTrialS (s : Nat → V) (w I z o x m n : Nat) :
    sat (zeroTrialF w I z o x m n) s ↔
      ZeroTrial (s w) (s I) (s z) (s o) (s x) (s m) (s n) := by
  simp only [zeroTrialF,ZeroTrial,exS,andS,trialDigitS,voidS,push]

def TrialMask (w I z o x m S : V) : Prop :=
  ∀ n, n ∈ S ↔ n ∈ w ∧ ZeroTrial w I z o x m n

def trialMaskF (w I z o x m S : Nat) : F :=
  .all (iffF (.mem 0 (S+1)) (both (.mem 0 (w+1))
    (zeroTrialF (w+1) (I+1) (z+1) (o+1) (x+1) (m+1) 0)))

theorem trialMaskS (s : Nat → V) (w I z o x m S : Nat) :
    sat (trialMaskF w I z o x m S) s ↔
      TrialMask (s w) (s I) (s z) (s o) (s x) (s m) (s S) := by
  simp only [trialMaskF,TrialMask,sat,iffS,andS,zeroTrialS,push]

def TrialBit (w I z o x m n v : V) : Prop :=
  (ZeroTrial w I z o x m n ∧ void v) ∨
    ((¬ ZeroTrial w I z o x m n) ∧ ∃ b, void b ∧ succ b v)

def trialBitF (w I z o x m n v : Nat) : F :=
  alt (both (zeroTrialF w I z o x m n) (voidF v))
    (both (.imp (zeroTrialF w I z o x m n) .bot) (ex (both (voidF 0) (succF 0 (v+1)))))

theorem trialBitS (s : Nat → V) (w I z o x m n v : Nat) :
    sat (trialBitF w I z o x m n v) s ↔
      TrialBit (s w) (s I) (s z) (s o) (s x) (s m) (s n) (s v) := by
  simp only [trialBitF,TrialBit,orS,andS,zeroTrialS,voidS,sat,Not,exS,succS,push]

def TrialReal (w I z o x m f : V) : Prop :=
  fam f (el w) ∧ ∀ n v, val f n v ↔ n ∈ w ∧ TrialBit w I z o x m n v

def trialRealF (w I z o x m f : Nat) : F :=
  both (rankFamF w f) (.all (.all (iffF (valF (f+2) 1 0) (both (.mem 1 (w+2))
    (trialBitF (w+2) (I+2) (z+2) (o+2) (x+2) (m+2) 1 0)))))

theorem trialRealS (s : Nat → V) (w I z o x m f : Nat) :
    sat (trialRealF w I z o x m f) s ↔
      TrialReal (s w) (s I) (s z) (s o) (s x) (s m) (s f) := by
  simp only [trialRealF,TrialReal,andS,rankFamS,sat,iffS,valS,trialBitS,push]

def TrialCell (w I z o x k m f : V) : Prop :=
  (void k ∧ TrialReal w I z o x m f) ∨
    ((∃ j, succ j k) ∧ TrialMask w I z o x m f) ∨ (lim k ∧ TrialStream w I z o x m f)

def trialCellF (w I z o x k m f : Nat) : F :=
  alt (both (voidF k) (trialRealF w I z o x m f))
    (alt (both (ex (succF 0 (k+1))) (trialMaskF w I z o x m f))
      (both (limF k) (trialStreamF w I z o x m f)))

theorem trialCellS (s : Nat → V) (w I z o x k m f : Nat) :
    sat (trialCellF w I z o x k m f) s ↔
      TrialCell (s w) (s I) (s z) (s o) (s x) (s k) (s m) (s f) := by
  simp only [trialCellF,TrialCell,orS,andS,voidS,trialRealS,exS,succS,trialMaskS,limS,trialStreamS,push]

theorem trialStream (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (gx : maps x w w) (mw : m ∈ w) :
    ∃ f, maps f w w ∧ ∀ g, TrialStream w I z o x m g ↔ g = f := by
  obtain ⟨f,gf,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (TrialDigit w I z o x m) (trialDigitF 2 3 4 5 6 7 1 0)
    (push w (push I (push z (push o (push x (fun _ => m)))))) (by intros; simp only [trialDigitS,push])
    (fun _ nw => trialFunctional H hw num gx mw nw)
  exact ⟨f,gf,fun g => ⟨fun h' => graphValUnique H h'.1 gf fun n v =>
    (h'.2 n v).trans (read n v).symm,fun e' => e'.symm ▸
      (show TrialStream w I z o x m f from ⟨gf,read⟩)⟩⟩

theorem trialMask (H : ZF V) (w I z o x m : V) :
    ∃ S, sub S w ∧ ∀ T, TrialMask w I z o x m T ↔ T = S := by
  obtain ⟨S,read⟩ := sep H w (ZeroTrial w I z o x m) (zeroTrialF 1 2 3 4 5 6 0)
    (push w (push I (push z (push o (push x (fun _ => m)))))) (by intro; simp only [zeroTrialS,push])
  have mask : TrialMask w I z o x m S := read
  exact ⟨S,fun n ns => ((read n).mp ns).1,fun T =>
    ⟨fun h' => ext H fun n => (h' n).trans (read n).symm,fun e' => e'.symm ▸ mask⟩⟩


end IU4102.Native
