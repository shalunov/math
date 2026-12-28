import RelayOffsetLinks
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

theorem image_tables (e : Inclusion V E)
    (M : Presentation O) (g : Generic O G) {W : Stock (extension M g)}
    (d : DyadicTables T D a M g W)
    {R' : IU11121.Forcing.Order E.toSets} (R : Presentation R')
    (b : Generic R' (imageFilter e G)) (k : Inclusion (extension R b) (extension M g))
    (s : Function.Surjective k.j) (t : ∀ x, k.j (b.name (e.j x)) = g.name x)
    (U : Stock (extension R b)) : DyadicTables (e.j T) (e.j D) (e.j a) R b U := by
  have good (v) (h : permitted E (e.j T) (e.j a) (imageFilter e G) v) : Triple U (b.name v) := by
    obtain ⟨x,m,rfl⟩ := original_permitted e h
    apply (iso_stock k s U W _).mpr
    rw [t]
    exact d.names x m
  refine ⟨good,?_,?_⟩
  · intro x j
    obtain ⟨v,m,l⟩ := d.full _ ((iso_stock k s U W x).mp j)
    exact ⟨_,(image_permitted e).mpr m,k.inj _ _ ((t _).trans l)⟩
  intro x y u v
  have hx := good _ u
  have hy := good _ v
  obtain ⟨x,m,rfl⟩ := original_permitted e u
  obtain ⟨y,n,rfl⟩ := original_permitted e v
  rw [image_linked,← d.compares _ _ m n]
  have l := iso_stock_order k s U W (b.name (e.j x)) (b.name (e.j y))
  rw [t,t] at l
  exact ⟨fun i => (l.mp ⟨hx,hy,i⟩).2.2,fun i => (l.mpr ⟨d.names _ m,d.names _ n,i⟩).2.2⟩

end IU13B2.Dyadic.InternalTree.Loom
