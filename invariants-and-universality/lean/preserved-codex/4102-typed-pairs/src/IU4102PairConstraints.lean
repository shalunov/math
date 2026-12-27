import IU4102PairRosters
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
def SharedIndex (c₀ c₁ k l : V) : Prop :=
  ∃ m, val c₀ m k ∧ val c₁ m l

def sharedIndexF (c₀ c₁ k l : Nat) : F :=
  ex (both (valF (c₀+1) 0 (k+1)) (valF (c₁+1) 0 (l+1)))

theorem sharedIndexS (s : Nat → V) (c₀ c₁ k l : Nat) :
    sat (sharedIndexF c₀ c₁ k l) s ↔
      SharedIndex (s c₀) (s c₁) (s k) (s l) := by
  simp only [sharedIndexF,SharedIndex,exS,andS,valS,push]

def InGroup (p k l : V) : Prop :=
  kernel p k l

def inGroupF (p k l : Nat) : F :=
  ex (both (valF (p+1) (k+1) 0) (valF (p+1) (l+1) 0))

theorem inGroupS (s : Nat → V) (p k l : Nat) :
    sat (inGroupF p k l) s ↔
      InGroup (s p) (s k) (s l) := by
  simp only [inGroupF,InGroup,kernel,exS,andS,valS,push]

def MemberPair (p₀ p₁ q₀ q₁ k l : V) : Prop :=
  ∃ b d, val p₀ k b ∧ val p₁ l d ∧ SharedIndex q₀ q₁ b d

def memberPairF (p₀ p₁ q₀ q₁ k l : Nat) : F :=
  ex (ex (both (valF (p₀+2) (k+2) 1) (both (valF (p₁+2) (l+2) 0)
    (sharedIndexF (q₀+2) (q₁+2) 1 0))))

theorem memberPairS (s : Nat → V) (p₀ p₁ q₀ q₁ k l : Nat) :
    sat (memberPairF p₀ p₁ q₀ q₁ k l) s ↔
      MemberPair (s p₀) (s p₁) (s q₀) (s q₁) (s k) (s l) := by
  simp only [memberPairF,MemberPair,exS,andS,valS,sharedIndexS,push]

def LinkBit (D i k l : V) : Prop :=
  ∃ m, rel D i k m ∧ l ∈ m

def linkBitF (D i k l : Nat) : F :=
  ex (both (relF (D+1) (i+1) (k+1) 0) (.mem (l+1) 0))

theorem linkBitS (s : Nat → V) (D i k l : Nat) :
    sat (linkBitF D i k l) s ↔
      LinkBit (s D) (s i) (s k) (s l) := by
  simp only [linkBitF,LinkBit,exS,andS,relS,sat,push]

def RawBelow (D D' k : V) : Prop :=
  ∀ i, i ∈ k → ∀ f, val D i f ↔ val D' i f

def rawBelowF (D D' k : Nat) : F :=
  .all (.imp (.mem 0 (k+1)) (.all (iffF (valF (D+2) 1 0) (valF (D'+2) 1 0))))

theorem rawBelowS (s : Nat → V) (D D' k : Nat) :
    sat (rawBelowF D D' k) s ↔
      RawBelow (s D) (s D') (s k) := by
  simp only [rawBelowF,RawBelow,sat,iffS,valS,push]

def SharedData (D D' k c₀ c₁ : V) : Prop :=
  ∀ m n, SharedIndex c₀ c₁ m n → ∀ x, rel D k m x ↔ rel D' k n x

def sharedDataF (D D' k c₀ c₁ : Nat) : F :=
  .all (.all (.imp (sharedIndexF (c₀+2) (c₁+2) 1 0)
    (.all (iffF (relF (D+3) (k+3) 2 0) (relF (D'+3) (k+3) 1 0)))))

theorem sharedDataS (s : Nat → V) (D D' k c₀ c₁ : Nat) :
    sat (sharedDataF D D' k c₀ c₁) s ↔
      SharedData (s D) (s D') (s k) (s c₀) (s c₁) := by
  simp only [sharedDataF,SharedData,sat,sharedIndexS,iffS,relS,push]

def ClassBits (D i c p : V) : Prop :=
  ∀ m n l, InGroup p m n → SharedIndex c c l l →
    (LinkBit D i m l ↔ LinkBit D i n l)

def classBitsF (D i c p : Nat) : F :=
  .all (.all (.all (.imp (inGroupF (p+3) 2 1) (.imp (sharedIndexF (c+3) (c+3) 0 0)
    (iffF (linkBitF (D+3) (i+3) 2 0) (linkBitF (D+3) (i+3) 1 0))))))

theorem classBitsS (s : Nat → V) (D i c p : Nat) :
    sat (classBitsF D i c p) s ↔
      ClassBits (s D) (s i) (s c) (s p) := by
  simp only [classBitsF,ClassBits,sat,inGroupS,sharedIndexS,iffS,linkBitS,push]

def ExtraBits (D j p q e : V) : Prop :=
  ∀ m n l, InGroup e m n → MemberPair p p q q l l →
    (LinkBit D j m l ↔ LinkBit D j n l)

def extraBitsF (D j p q e : Nat) : F :=
  .all (.all (.all (.imp (inGroupF (e+3) 2 1) (.imp (memberPairF (p+3) (p+3) (q+3) (q+3) 0 0)
    (iffF (linkBitF (D+3) (j+3) 2 0) (linkBitF (D+3) (j+3) 1 0))))))

theorem extraBitsS (s : Nat → V) (D j p q e : Nat) :
    sat (extraBitsF D j p q e) s ↔
      ExtraBits (s D) (s j) (s p) (s q) (s e) := by
  simp only [extraBitsF,ExtraBits,sat,inGroupS,memberPairS,iffS,linkBitS,push]

def CrossBits (D D' i c₀ c₁ p₀ p₁ q₀ q₁ : V) : Prop :=
  ∀ m n r b, MemberPair p₀ p₁ q₀ q₁ m n → SharedIndex c₀ c₁ r b →
    (LinkBit D i m r ↔ LinkBit D' i n b)

def crossBitsF (D D' i c₀ c₁ p₀ p₁ q₀ q₁ : Nat) : F :=
  .all (.all (.all (.all (.imp (memberPairF (p₀+4) (p₁+4) (q₀+4) (q₁+4) 3 2)
    (.imp (sharedIndexF (c₀+4) (c₁+4) 1 0)
      (iffF (linkBitF (D+4) (i+4) 3 1) (linkBitF (D'+4) (i+4) 2 0)))))))

theorem crossBitsS (s : Nat → V) (D D' i c₀ c₁ p₀ p₁ q₀ q₁ : Nat) :
    sat (crossBitsF D D' i c₀ c₁ p₀ p₁ q₀ q₁) s ↔
      CrossBits (s D) (s D') (s i) (s c₀) (s c₁) (s p₀) (s p₁) (s q₀) (s q₁) := by
  simp only [crossBitsF,CrossBits,sat,memberPairS,sharedIndexS,iffS,linkBitS,push]


end IU4102.Native
