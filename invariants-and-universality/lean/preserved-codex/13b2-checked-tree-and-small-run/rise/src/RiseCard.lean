import RisePalette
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

theorem profile_bound (h : CH V) (u : V.mem β V.omegaTwo) (θ : Formula) (P L Γ : V.obj) :
    ∃ B, V.AtMost B V.omegaOne ∧
      ∀ A f n Z, Count V A → V.Map f V.omega A → V.mem n V.omega →
        Profile V θ P L Γ V.omega A f β n Z → V.mem Z B := by
  obtain ⟨X,x,a⟩ := palette h (ordinal_small u)
  obtain ⟨Y,y,b⟩ := row_palette h u
  obtain ⟨R,r,c⟩ := bit_palette (θ₀ := θ) (P := P) (L := L) (Γ := Γ) h u
  obtain ⟨K,k⟩ := V.cartesian V.omega X
  obtain ⟨I,i⟩ := V.cartesian Y Y
  obtain ⟨J,j⟩ := V.cartesian R R
  obtain ⟨S,s⟩ := V.cartesian I J
  obtain ⟨L',l⟩ := V.cartesian (C V) S
  obtain ⟨B,w⟩ := V.cartesian K L'
  refine ⟨_,product_one (product_one (count_bound V) x k)
    (product_one (small_of_equinum h) (product_one (product_one y y i)
      (product_one r r j) s) l) w,?_⟩
  rintro A f n Z q t m ⟨Y',U,_,_,_,_,_,_,_,⟨_,_,rfl,rfl,rfl⟩,rfl,rfl,rfl,o,d,e,v,g,g'⟩
  have p := trans (sub_bound (show V.sub Y' A from fun _ y => ((o _).mp y).1)) q
  have z : V.sub Y' β := fun _ y => ((o _).mp y).2
  have i₀ : V.mem U (C V) := by
    apply (V.laws.power_spec _ _).mpr
    intro n t₀
    obtain ⟨_,k,_⟩ := (d _).mp t₀
    exact (pair_domain t k).1
  exact (product_entry w _ _).mpr ⟨(product_entry k _ _).mpr ⟨m,a _ p z⟩,
    (product_entry l _ _).mpr ⟨i₀,(product_entry s _ _).mpr
      ⟨(product_entry i _ _).mpr ⟨b _ _ _ _ p z t _ e,b _ _ _ _ p z t _ v⟩,
       (product_entry j _ _).mpr ⟨c _ _ _ _ p z t _ g,c _ _ _ _ p z t _ g'⟩⟩⟩⟩

end IU13B2.Dyadic.InternalTree.Rise
