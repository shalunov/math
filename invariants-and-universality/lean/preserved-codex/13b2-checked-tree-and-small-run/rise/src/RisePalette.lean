import RiseDraw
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

def CH (V : ZFCModel.{0}) := V.Equinum (C V) V.omegaOne

theorem product_one (m : V.AtMost A V.omegaOne) (n : V.AtMost B V.omegaOne)
    (t : V.Product A B T) : V.AtMost T V.omegaOne := by
  obtain ⟨_,z⟩ := V.cartesian V.omegaOne V.omegaOne
  exact ZFCModel.trans (product_bound t z m n) (square (one_inf V) z)

theorem palette (h : CH V) (m : V.AtMost X V.omegaOne) :
    ∃ B, V.AtMost B V.omegaOne ∧
      ∀ z, Count V z → V.sub z X → V.mem z B := by
  obtain ⟨B,e⟩ := V.cut (V.power X) (V.env V.omega)
    (fun s => V.AtMost (s 0) (s 1)) (by apply ZFCModel.D.atMost)
  exact ⟨B,countable_family (one_inf V) (continuum_power V h) m
    (fun _ v => ⟨(V.laws.power_spec _ _).mp ((e _).mp v).1,((e _).mp v).2⟩),
    fun _ a b => (e _).mpr ⟨(V.laws.power_spec _ _).mpr b,a⟩⟩

theorem row_palette (h : CH V) (u : V.mem β V.omegaTwo) :
    ∃ B, V.AtMost B V.omegaOne ∧
      ∀ Y f A D, Count V Y → V.sub Y β → V.Map f V.omega A →
        ∀ b', RowPart V b' Y f D → V.mem D B := by
  obtain ⟨T,t⟩ := V.cartesian β V.omega
  obtain ⟨B,m,l⟩ := palette h (product_one (ordinal_small u) (count_bound V) t)
  refine ⟨B,m,?_⟩
  intro Y f A D c s g b' w
  obtain ⟨X,k⟩ := V.cartesian Y V.omega
  have i : V.sub D X := by
    intro z e
    obtain ⟨_,_,_,rfl,v,a,_⟩ := (w _).mp e
    exact (product_entry k _ _).mpr ⟨v,(pair_domain g a).1⟩
  refine l _ (trans (sub_bound i) (count_product k c (refl_bound _ _))) ?_
  intro z e
  obtain ⟨_,_,j,v,rfl⟩ := (k _).mp (i _ e)
  exact (product_entry t _ _).mpr ⟨s _ j,v⟩

theorem bit_palette (h : CH V) (u : V.mem β V.omegaTwo) :
    ∃ B, V.AtMost B V.omegaOne ∧
      ∀ Y f A D, Count V Y → V.sub Y β → V.Map f V.omega A →
        ∀ b', BitPart V θ₀ b' P L Γ V.omega Y f D → V.mem D B := by
  obtain ⟨T,t⟩ := V.cartesian β V.omega
  obtain ⟨X,x⟩ := V.cartesian V.omega V.omega
  obtain ⟨H,z⟩ := V.cartesian T X
  obtain ⟨B,m,l⟩ := palette h (product_one (product_one (ordinal_small u) (count_bound V) t)
    (trans (V.omega_square x) (count_bound V)) z)
  refine ⟨B,m,?_⟩
  intro Y f A D c s g b' w
  obtain ⟨R,k⟩ := V.cartesian Y V.omega
  obtain ⟨K,j⟩ := V.cartesian R X
  have i : V.sub D K := by
    intro u e
    obtain ⟨_,_,_,_,_,_,_,⟨_,_,rfl,rfl,rfl⟩,v,v',a,b,_⟩ := (w _).mp e
    exact (product_entry j _ _).mpr ⟨(product_entry k _ _).mpr ⟨v,(pair_domain g a).1⟩,
      (product_entry x _ _).mpr ⟨(pair_domain g b).1,v'⟩⟩
  refine l _ (trans (sub_bound i) (count_product j (count_product k c (refl_bound _ _))
    (V.omega_square x))) ?_
  intro y e
  obtain ⟨_,_,j',v,rfl⟩ := (j _).mp (i _ e)
  obtain ⟨_,_,a,d,rfl⟩ := (k _).mp j'
  exact (product_entry z _ _).mpr ⟨(product_entry t _ _).mpr ⟨s _ a,d⟩,v⟩

end IU13B2.Dyadic.InternalTree.Rise
