import RiseReadArray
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

theorem cut_CH (sys : System V P L T D₀ φ₀ ψ₀) (h : CH V)
    (j : V.mem J V.omegaTwo) (k : Cut V P J Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G) :
    CH (extension M g) := by
  let E := extension M g
  let e := checkInclusion M g
  have t : e.j V.omegaTwo = E.omegaTwo := omega_two sys h (.inl j) k M g
  have v : e.j V.omegaOne = E.omegaOne := omega_one sys (.inl j) k M g
  have nz : ¬ E.AtMost (e.j V.omegaTwo) (C E) := by
    rintro ⟨f,l,z⟩
    obtain ⟨U,r⟩ := read_array M g V.omegaTwo l
    apply no_family (U := U) sys h j k g
    intro α β i y w
    have a := (e.mem _ _).mpr i
    have b := (e.mem _ _).mpr y
    apply e.inj _ _ (z _ _ a b _)
    apply E.laws.ext
    intro x
    by_cases u : E.mem x E.omega
    · obtain ⟨n,n₀,rfl⟩ := (digit e _).mp u
      exact (r _ _ i n₀).symm.trans ((w _ n₀).trans (r _ _ y n₀))
    exact iff_of_false (fun m => u (((E.laws.power_spec _ _).mp (l.2 _ a).1) _ m))
      (fun m => u (((E.laws.power_spec _ _).mp (l.2 _ b).1) _ m))
  rw [t] at nz
  apply ZFCModel.antisymm
  · obtain ⟨a,o,u⟩ := E.laws.choice (C E)
    rcases ord_compare o E.laws.omegaTwo_spec.1.1 with d|d
    · exact (nz (trans (sub_bound d) (sym_bound u))).elim
    exact trans (small_of_equinum u) (ordinal_small d)
  rw [←v]
  apply trans (lift_bound e (sym_bound h))
  apply sub_bound
  intro x a
  obtain ⟨p,y,rfl⟩ := (e.members _ _).mp a
  apply (E.laws.power_spec _ _).mpr
  intro n n₀
  obtain ⟨i,i₀,rfl⟩ := (e.members _ _).mp n₀
  exact (digit e _).mpr ⟨i,((V.laws.power_spec _ _).mp y) _ i₀,rfl⟩

end IU13B2.Dyadic.InternalTree.Rise
