import RiseFirstUncountable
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

theorem square_reals (j : V.Product (C V) (C V) X) : V.AtMost X (C V) := by
  obtain ⟨B,b⟩ := V.cartesian V.omega V.omega
  let z := V.empty
  let u := V.succ z
  have z₀ := V.laws.infinity.1.1
  have u₀ := V.laws.infinity.1.2 _ z₀
  obtain ⟨_,h⟩ := V.relate X (V.power B) (push z (V.env u))
    (fun e => ∃ x y, e 0 = V.ordered x y ∧
      (∀ i, V.mem i x ↔ V.atPair (e 1) (e 2) i) ∧ (∀ i, V.mem i y ↔ V.atPair (e 1) (e 3) i))
    (by int16410)
  refine trans (disjoint_codes h ?_ ?_) (power_mono (V.omega_square b))
  · intro a m
    obtain ⟨x,y,i,k,rfl⟩ := (j _).mp m
    obtain ⟨R,r⟩ := V.cut B (push x (push y (push z (V.env u))))
      (fun s => ∃ i, (V.mem i (s 1) ∧ s 0 = V.ordered (s 3) i) ∨
                     (V.mem i (s 2) ∧ s 0 = V.ordered (s 4) i)) (by int16410)
    change ∀ a, V.mem a R ↔ V.mem a B ∧ ∃ i, (V.mem i x ∧ a = V.ordered z i) ∨
      (V.mem i y ∧ a = V.ordered u i) at r
    refine ⟨R,(V.laws.power_spec _ _).mpr (fun _ e => ((r _).mp e).1),x,y,rfl,?_,?_⟩
    · intro l
      refine ⟨fun e => (r _).mpr ⟨(product_entry b _ _).mpr
        ⟨z₀,(V.laws.power_spec _ _).mp i _ e⟩,_,.inl ⟨e,rfl⟩⟩,?_⟩
      intro t
      rcases ((r _).mp t).2 with ⟨_,⟨g,j⟩|⟨_,j⟩⟩
      · exact (ordered_inj (M := V) j).2.symm ▸ g
      exact (V.succ_ne _ (ordered_inj (M := V) j).1.symm).elim
    intro l
    refine ⟨fun e => (r _).mpr ⟨(product_entry b _ _).mpr
      ⟨u₀,(V.laws.power_spec _ _).mp k _ e⟩,_,.inr ⟨e,rfl⟩⟩,?_⟩
    intro t
    rcases ((r _).mp t).2 with ⟨_,⟨_,j⟩|⟨g,j⟩⟩
    · exact (V.succ_ne _ (ordered_inj (M := V) j).1).elim
    exact (ordered_inj (M := V) j).2.symm ▸ g
  rintro _ _ _ _ _ _ ⟨x,y,rfl,a,c⟩ ⟨u,v,rfl,d,e⟩
  rw [V.laws.ext x u (fun i => (a i).trans (d i).symm),
    V.laws.ext y v (fun i => (c i).trans (e i).symm)]

end IU13B2.Dyadic.InternalTree.Rise
