import RelayProjection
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
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem candidate_restriction (it : Iteration V P L T D₀)
    (w : Rise.Ready V P L A) (s : selectedChecks V P L H A U f forms l)
    (h : Universe V k χ H) (i : V.mem a V.omegaTwo) (j : V.mem a A)
    (c : Cut V P a Q) (t : LocalFilter V (V.app f P) (V.app f L) U I) :
    LocalFilter V (V.app f Q) (V.app f L) U (segment V I (V.app f Q)) := by
  let J := pullLocal V A f I
  have eq : ownFilter V A f J = I := pulled_filter s.1.c t
  have o := s.1
  have m := (own_local o.c h.transitive o.dense w.2.1 o.oldOrder (G := J)).mp (eq.symm ▸ t)
  have q := (o.cuts _ _ j c).1
  have p := candidate_segment it w i j c m
  have b : segment V (Reading.Trace V A J) Q = Reading.Trace V A (segment V J Q) := by
    ext x; exact and_assoc
  rw [b] at p
  have y := (own_local o.c h.transitive o.dense q o.oldOrder (G := segment V J Q)).mpr p
  rwa [projected_own o.c q,eq] at y

theorem candidate_view (w : Rise.Ready V P L A)
    (s : selectedChecks V P L H A U f forms l) (h : Universe V k χ H)
    (st : Cross.Stage V P L T D₀ Q R a) (j : V.mem a A) (z : V.Product U U D)
    (t : LocalFilter V (V.app f P) (V.app f L) U I) (v : Visible e G₀ I) :
    let J := segment V I (V.app f Q)
    ∃ B, Visible e B J ∧
      PrefixView st k χ H A U f D forms (fragmentList ++ l) e (pullLocal V A f J) B := by
  intro J
  have m := candidate_restriction st.it w s h st.here j st.left t
  obtain ⟨B,b⟩ := visible_segment v (V.app f Q)
  exact ⟨B,b,local_view s h st j z m b⟩

end IU13B2.Dyadic.InternalTree.Loom
