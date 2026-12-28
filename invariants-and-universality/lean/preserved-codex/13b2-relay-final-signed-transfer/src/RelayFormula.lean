import RelayAlgebra
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull

def pairSentence : Formula := .all (.all (ex (IU11121.Forcing.Syntax.pair 2 1 0)))

def joinSentence : Formula :=
  .all (ex (.all (iffF (.mem 0 1) (ex (both (.mem 0 3) (.mem 1 0))))))

def productSentence : Formula :=
  .all (.all (ex (.all (iffF (.mem 0 1)
    (ex (ex (both (.mem 1 5) (both (.mem 0 4) (IU11121.Forcing.Syntax.ordered 1 0 2)))))))))

def pairClosed (V : ZFCModel.{0}) (H : V.obj) :=
  ∀ a b, V.mem a H → V.mem b H → V.mem (V.pair a b) H

theorem pair_sentence (h : V.isTrans H) (s : Nat → V.obj) :
    Sat V H s pairSentence ↔ pairClosed V H := by
  constructor
  · intro k a b i j
    obtain ⟨v,w,e⟩ := (inside_ex _ _ _ _).mp (k a i b j)
    have q : v = V.pair a b :=
      (inside_pair h (push v (push b (push a s))) 2 1 0 i j w).mp e
    exact q ▸ w
  intro k a i b j
  have m := k a b i j
  exact (inside_ex _ _ _ _).mpr ⟨_,m,(inside_pair h
    (push (V.pair a b) (push b (push a s))) 2 1 0 i j m).mpr rfl⟩

theorem join_sentence (h : V.isTrans H) (s : Nat → V.obj) :
    Sat V H s joinSentence ↔ ∀ x, V.mem x H → V.mem (V.sUnion x) H := by
  have rule (x t z : V.obj) (i : V.mem x H) :
      Sat V H (push z (push t (push x s)))
        (iffF (.mem 0 1) (ex (both (.mem 0 3) (.mem 1 0)))) ↔
      (V.mem z t ↔ V.mem z (V.sUnion x)) := by
    rw [inside_iff,inside_ex,V.laws.union_spec]
    simp only [inside_both]
    change ((V.mem z t ↔ ∃ b, V.mem b H ∧ V.mem b x ∧ V.mem z b) ↔ _)
    exact iff_congr Iff.rfl (exists_congr fun _ =>
      and_iff_right_of_imp fun e => h _ i _ e.1)
  constructor
  · intro k x i
    obtain ⟨t,m,w⟩ := (inside_ex _ _ _ _).mp (k x i)
    have eq : t = V.sUnion x := by
      apply V.laws.ext
      intro z
      constructor
      · exact fun y => ((rule x t z i).mp (w z (h _ m _ y))).mp y
      intro y
      obtain ⟨b,l,r⟩ := (V.laws.union_spec _ _).mp y
      exact ((rule x t z i).mp (w z (h _ (h _ i _ l) _ r))).mpr y
    exact eq ▸ m
  intro k x i
  exact (inside_ex _ _ _ _).mpr ⟨_,k x i,fun z _ => (rule _ _ z i).mpr Iff.rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
