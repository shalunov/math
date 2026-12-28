import RiseCriterion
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

theorem ground_carrier_empty (V : ZFCModel.{0}) :
    CutOut V (Condition V) V.empty V.empty V.empty := by
  refine ⟨V.power V.empty,V.laws.power_spec _,?_⟩
  intro t
  refine ⟨fun u => (V.laws.empty_spec _ u).elim,?_⟩
  rintro ⟨_,_,_,_,_,_,_,⟨_,⟨_,h,_⟩,_⟩,_⟩
  exact (V.laws.empty_spec _ h).elim

theorem bad_constant (V : ZFCModel.{0}) :
    ¬CutOut V (Condition V) V.omega V.omega V.omega := by
  rintro ⟨_,_,h⟩
  obtain ⟨p,y,_,_,r,_⟩ := (h V.empty).mp V.laws.infinity.1.1
  exact V.laws.empty_spec _ (r.symm ▸ (show V.mem (V.singleton p) (V.ordered p y) from
    (V.laws.pair_spec _ _ _).mpr (.inl rfl)))

theorem force_actual [Countable V.obj] (d : Describes Condition φ₀) (s : Nat → V.obj)
    (_v : O.valid p) (all : ∀ {G : Set V.obj} (g : Generic O G),
      p ∈ G → φ₀.holds g.mem (g.name ∘ s)) : Forces O s φ₀ p := by
  cases φ₀ with
  | eq i j => exact (bad_constant V ((d V (V.env V.omega)).mp rfl)).elim
  | mem i j => exact (V.laws.empty_spec _ ((d V (V.env V.empty)).mpr (ground_carrier_empty V))).elim
  | bot => exact False.elim ((d V (V.env V.empty)).mpr (ground_carrier_empty V))
  | imp u w =>
    intro q t r
    obtain ⟨G,g,i⟩ := generate O t.1
    have hv := all g (g.weaker _ i _ t) ((g.truth s u).mpr ⟨q,i,r⟩)
    obtain ⟨y,b,c⟩ := (g.truth s w).mp hv
    obtain ⟨z,_,a,l⟩ := g.directed q i y b
    exact ⟨z,a,IU11121.Forcing.monotone _ _ _ c l⟩
  | all w =>
    intro x q t
    obtain ⟨G,g,i⟩ := generate O t.1
    have hv := all g (g.weaker _ i _ t) (g.name x)
    have e : push (g.name x) (g.name ∘ s) = g.name ∘ push x s := by funext j; cases j <;> rfl
    rw [e] at hv
    obtain ⟨y,b,c⟩ := (g.truth (push x s) w).mp hv
    obtain ⟨z,_,a,l⟩ := g.directed q i y b
    exact ⟨z,a,IU11121.Forcing.monotone _ _ _ c l⟩

end IU13B2.Dyadic.InternalTree.Rise
