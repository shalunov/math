import IU4102JointTransport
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

def permutationF (w f : Nat) : F :=
  both (mapsF f w w)
    (both (.all (.all (.all (.imp (valF (f+3) 2 0)
      (.imp (valF (f+3) 1 0) (.eq 2 1))))))
      (.all (.imp (.mem 0 (w+1)) (ex (valF (f+2) 0 1)))))

theorem permutationS (s : Nat → V) (w f : Nat) :
    sat (permutationF w f) s ↔ SlotPermutation (s w) (s f) := by
  simp only [permutationF,SlotPermutation,inj,onto,el,andS,mapsS,sat,valS,exS,push]

def BankParentLaw (w a L W U : V) : Prop :=
  ∀ i j k l m n, rel U i k l → rel U j m n →
    (PhysicalParent w a L W i k j m ↔ PhysicalParent w a L W i l j n)

def bankParentLawF (w a L W U : Nat) : F :=
  .all (.all (.all (.all (.all (.all (.imp (relF (U+6) 5 3 2) (.imp (relF (U+6) 4 1 0)
    (iffF (physicalParentF (w+6) (a+6) (L+6) (W+6) 5 3 4 1)
      (physicalParentF (w+6) (a+6) (L+6) (W+6) 5 2 4 0)))))))))

theorem bankParentLawS (s : Nat → V) (w a L W U : Nat) :
    sat (bankParentLawF w a L W U) s ↔
      BankParentLaw (s w) (s a) (s L) (s W) (s U) := by
  simp only [bankParentLawF,BankParentLaw,sat,relS,iffS,physicalParentS,push]

theorem bankSpace (H : ZF V) (w a L W : V) : internal (TreeAction w a L W) := by
  obtain ⟨B,rb⟩ := graphSpace H w w
  obtain ⟨C,rc⟩ := sep H B (SlotPermutation w)
    (permutationF 1 0) (fun _ => w) (by intro; simp only [permutationS,push])
  have hc (f : V) : f ∈ C ↔ SlotPermutation w f :=
    (rc f).trans (and_iff_right_of_imp fun g => (rb f).mpr g.1)
  obtain ⟨Y,ry⟩ := graphSpace H a C
  obtain ⟨Z,rz⟩ := sep H Y (BankParentLaw w a L W)
    (bankParentLawF 1 2 3 4 0) (push w (push a (push L fun _ => W)))
    (by intro; simp only [bankParentLawS,push])
  refine ⟨Z,fun U => (rz U).trans ?_⟩
  constructor
  · rintro ⟨uy,par⟩
    have gu := (ry U).mp uy
    exact ⟨⟨retype gu fun _ f v => (hc f).mp (typed gu v).2⟩,par⟩
  · intro g
    exact ⟨(ry U).mpr (retype g.family fun _ f v => (hc f).mpr (typed g.family v).2),g.parent⟩

def bankBelowF (U U' k : Nat) : F :=
  .all (.imp (.mem 0 (k+1)) (.all (.all (iffF (relF (U+3) 2 1 0) (relF (U'+3) 2 1 0)))))

theorem bankBelowS (s : Nat → V) (U U' k : Nat) :
    sat (bankBelowF U U' k) s ↔ BankBelow (s U) (s U') (s k) := by
  simp only [bankBelowF,BankBelow,sat,iffS,relS,push]

def respectsF (i U U' : Nat) (p q : F) : F :=
  .all (.all (.all (.all (.imp (relF (U+4) (i+4) 3 2)
    (.imp (relF (U'+4) (i+4) 1 0) (iffF p q))))))

def respectSharedIndexF (i U U' c₀ c₁ : Nat) : F :=
  respectsF i U U' (sharedIndexF (c₀+4) (c₁+4) 3 1) (sharedIndexF (c₀+4) (c₁+4) 2 0)

theorem respectSharedIndexS (s : Nat → V) (i U U' c₀ c₁ : Nat) :
    sat (respectSharedIndexF i U U' c₀ c₁) s ↔
      Respects (s i) (s U) (s U') (SharedIndex (s c₀) (s c₁)) := by
  simp only [respectSharedIndexF,respectsF,Respects,sat,relS,iffS,sharedIndexS,push]

def respectInGroupF (i U U' p : Nat) : F :=
  respectsF i U U' (inGroupF (p+4) 3 1) (inGroupF (p+4) 2 0)

theorem respectInGroupS (s : Nat → V) (i U U' p : Nat) :
    sat (respectInGroupF i U U' p) s ↔
      Respects (s i) (s U) (s U') (InGroup (s p)) := by
  simp only [respectInGroupF,respectsF,Respects,sat,relS,iffS,inGroupS,push]

def respectMemberPairF (i U U' p₀ p₁ q₀ q₁ : Nat) : F :=
  respectsF i U U' (memberPairF (p₀+4) (p₁+4) (q₀+4) (q₁+4) 3 1) (memberPairF (p₀+4) (p₁+4) (q₀+4) (q₁+4) 2 0)

theorem respectMemberPairS (s : Nat → V) (i U U' p₀ p₁ q₀ q₁ : Nat) :
    sat (respectMemberPairF i U U' p₀ p₁ q₀ q₁) s ↔
      Respects (s i) (s U) (s U') (MemberPair (s p₀) (s p₁) (s q₀) (s q₁)) := by
  simp only [respectMemberPairF,respectsF,Respects,sat,relS,iffS,memberPairS,push]



end IU4102.Native
