import RiseRealSize
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

def Numbering (V : ZFCModel.{0}) (f X o : V.obj) :=
  (∀ x, V.mem x X → ∃ r, V.atPair f x r ∧ V.sub r o) ∧
  (∀ x r s, V.mem x X → V.atPair f x r → V.atPair f x s → r = s) ∧
  ∀ x y r, V.mem x X → V.mem y X → V.atPair f x r → V.atPair f y r → x = y

def Light (V : ZFCModel.{0}) (f x i : V.obj) :=
  ∃ r, V.atPair f x r ∧ V.mem i r

theorem number (m : V.AtMost X (C V)) : ∃ f, Numbering V f X V.omega := by
  obtain ⟨u,a,d⟩ := m
  refine ⟨u,fun _ b => ⟨_,(a.2 _ b).2,(V.laws.power_spec _ _).mp (a.2 _ b).1⟩,?_,?_⟩
  · exact fun _ _ _ _ h k => (map_at a h).symm.trans (map_at a k)
  exact fun _ _ _ l k v w => d _ _ l k ((map_at a v).trans (map_at a w).symm)

theorem numbers_agree (h : Numbering V f X o) (i : V.mem x X) (j : V.mem y X)
    (m : ∀ n, V.mem n o → (Light V f x n ↔ Light V f y n)) : x = y := by
  obtain ⟨a,s,t⟩ := h.1 _ i
  obtain ⟨b,u,v⟩ := h.1 _ j
  have e : a = b := by
    apply V.laws.ext
    intro n
    constructor
    · intro d
      obtain ⟨_,k,r⟩ := (m _ (t _ d)).mp ⟨_,s,d⟩
      exact (h.2.1 _ _ _ j k u) ▸ r
    intro d
    obtain ⟨_,k,r⟩ := (m _ (v _ d)).mpr ⟨_,u,d⟩
    exact (h.2.1 _ _ _ i k s) ▸ r
  subst a
  exact h.2.2 _ _ _ i j s u

def Encodes (φ : Formula) (F : (V : ZFCModel.{0}) → V.obj → V.obj → V.obj → Prop) :=
  ∀ (V : ZFCModel.{0}) (s : Nat → V.obj), φ.holds V.mem s ↔ F V (s 0) (s 1) (s 2)

theorem numbering_code : ∃ φ, Encodes φ Numbering := by
  change Uniform _
  unfold Numbering
  packetFO

theorem lamp_code : ∃ φ, Encodes φ Light := by
  change Uniform _
  unfold Light
  packetFO

end IU13B2.Dyadic.InternalTree.Rise
