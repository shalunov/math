import RiseContinuity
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

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

theorem split_rows (V : ZFCModel.{0}) (P I U : V.obj) :
    ∃ N Y, V.Map N V.omegaTwo Y ∧ ∀ x, V.mem x V.omegaTwo → ∀ i, V.mem i I → ∀ p, V.mem p P →
      (V.atPair (V.app N x) i p ↔ V.atPair U (V.ordered x i) p) := by
  obtain ⟨Z,z⟩ := V.cartesian I P
  obtain ⟨D,d⟩ := V.relate V.omegaTwo (V.power Z) (push I (push P (V.env U)))
    (fun s => ∀ i p, V.mem i (s 2) → V.mem p (s 3) → (V.atPair (s 1) i p ↔
      ∃ y, y = V.ordered (s 0) i ∧ V.atPair (s 4) y p)) (by int16410)
  obtain ⟨N,m,r⟩ := select d (fun x _ => by
    obtain ⟨A,a⟩ := V.relate I P (push x (V.env U))
      (fun t => ∃ y, y = V.ordered (t 2) (t 0) ∧ V.atPair (t 3) y (t 1)) (by int16410)
    exact ⟨A,(V.laws.power_spec _ _).mpr (fun _ i => (z _).mpr (a.1 _ i)),a.2⟩)
  refine ⟨_,_,m,?_⟩
  intro x h i j p k
  apply (r _ h _ _ j k).trans
  exact ⟨fun ⟨_,rfl,b⟩ => b,fun b => ⟨_,rfl,b⟩⟩

theorem banks (sys : System V P L T D₀ φ₀ ψ₀)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (I : V.obj) (Z : (extension M g).obj) :
    ∃ N Y, V.Map N V.omegaTwo Y ∧ ∀ x, V.mem x V.omegaTwo → ∀ i, V.mem i I →
      (Bank13B2.read V G (V.app N x) i ↔
        (extension M g).atPair Z ((checkInclusion M g).j x) ((checkInclusion M g).j i)) := by
  obtain ⟨τ,rfl⟩ := as_name g Z
  obtain ⟨Y,t⟩ := V.cartesian V.omegaTwo I
  obtain ⟨U,w⟩ := Cross.digits M Y τ
  obtain ⟨N,_,m,r⟩ := split_rows V P I U
  refine ⟨_,_,m,?_⟩
  intro x k i a
  unfold Sets.atPair
  rw [←(checkInclusion M g).ordered]
  apply Iff.trans _ (digit_mem M w g ((product_entry t _ _).mpr ⟨k,a⟩)).symm
  exact exists_congr fun p => and_congr_right fun h => r _ k _ a p (g.valid _ h)

end IU13B2.Dyadic.InternalTree.Rise
