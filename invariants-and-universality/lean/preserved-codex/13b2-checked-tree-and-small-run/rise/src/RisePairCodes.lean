import RiseValueBound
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

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}


theorem diagonal_bound (V : ZFCModel.{0}) (T : V.obj) : ¬ V.AtMost (V.power T) T := by
  rintro ⟨f,m,k⟩
  obtain ⟨D,d⟩ := V.cut T (V.env f)
    (fun s => ¬ ∃ x, V.atPair (s 1) x (s 0) ∧ V.mem (s 0) x) (by int16410)
  change ∀ i, V.mem i D ↔ V.mem i T ∧ ¬ ∃ x, V.atPair f x i ∧ V.mem i x at d
  have t : V.mem D (V.power T) := (V.laws.power_spec _ _).mpr (fun _ i => ((d _).mp i).1)
  obtain ⟨i,w⟩ := m.2 _ t
  have n : ¬ V.mem (V.app f D) D := fun a => ((d _).mp a).2 ⟨_,w,a⟩
  apply n
  refine (d _).mpr ⟨i,?_⟩
  rintro ⟨_,l,b⟩
  exact n (k _ _ (pair_domain m l).1 t (map_at m l) ▸ b)

theorem into_power (V : ZFCModel.{0}) (T : V.obj) : V.AtMost T (V.power T) := by
  obtain ⟨_,h⟩ := V.relate T (V.power T) (V.env T)
    (fun s => ∀ y, V.mem y (s 1) ↔ y = s 0) (by int16410)
  change V.Rel T (V.power T) _ (fun x B => ∀ y, V.mem y B ↔ y = x) at h
  apply disjoint_codes h
  · intro x m
    have a (y) : V.mem y (V.singleton x) ↔ y = x :=
      (V.laws.pair_spec _ _ _).trans or_self_iff
    exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ i => ((a _).mp i).symm ▸ m),a⟩
  exact fun _ _ _ _ _ _ k l => (l _).mp ((k _).mpr rfl)

theorem pair_codes (m : V.AtMost A U) (n : V.AtMost B U) (p : V.Product A B T) :
    V.AtMost T (V.power (V.power U)) := by
  obtain ⟨R,h⟩ := V.cartesian U U
  refine trans (product_bound p h m n) (sub_bound ?_)
  intro z l
  obtain ⟨x,y,i,j,rfl⟩ := (h _).mp l
  apply (V.laws.power_spec _ _).mpr
  intro t k
  apply (V.laws.power_spec _ _).mpr
  intro w v
  rcases (V.laws.pair_spec _ _ _).mp k with rfl|rfl
  · exact ((V.laws.pair_spec _ _ _).mp v).elim (fun e => e.symm ▸ i) (fun e => e.symm ▸ i)
  exact ((V.laws.pair_spec _ _ _).mp v).elim (fun e => e.symm ▸ i) (fun e => e.symm ▸ j)

theorem prep_pairs (t : V.Product V.omegaOne (pres V).carrier T) :
    V.AtMost T (V.power (V.power (V.power (V.power (V.power (C V)))))) :=
  pair_codes (trans (many_reals V) (trans (into_power _ _)
    (trans (into_power _ _) (into_power _ _)))) (preparation_bound V) t

end IU13B2.Dyadic.InternalTree.Rise
