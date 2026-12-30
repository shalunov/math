import B2MoveHeights
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
variable {gs : Set V.obj} {z : Generic (levyOrder V δ) gs}

open IU13B1.Large

theorem highOffers.generic {F : (extension (levyPresentation V δ) z).obj}
    (r : Inaccessible V δ) (v : V.Map d δ δ) (u : highOffers V δ d A)
    (h : moveReadback V z ρ F) :
    let e := checkInclusion (levyPresentation V δ) z
    let E := extension (levyPresentation V δ) z
    ∀ K, (∀ j, V.mem j δ → E.app K (e.j (V.app ρ j)) = e.j (V.app d j)) →
      ∀ b, E.mem b E.omega → ∃ i x, E.mem i E.omega ∧ E.mem b i ∧ V.mem x δ ∧ V.mem x A ∧
        E.app F i = e.j (V.app ρ x) ∧
        ∀ j, E.mem j i → E.mem (E.app K (E.app F j)) (E.app K (E.app F i)) := by
  intro e E K acts b w
  obtain ⟨J,a⟩ := height_comparison v
  obtain ⟨i,x,l,k,m,t,s,c⟩ := (u.rows r v a).in_extension r.2.1 h b w
  refine ⟨i,x,l,k,m,t,s,?_⟩
  intro j p
  obtain ⟨y,f,g,q⟩ := c j p
  rw [q,s,acts _ f,acts _ m]
  exact (e.mem _ _).mpr ((a _ _ f m).mp g)

def groundOffers (V : ZFCModel.{0}) {δ : V.obj} {gs : Set V.obj}
    (z : Generic (levyOrder V δ) gs) (ρ : V.obj)
    (F : (extension (levyPresentation V δ) z).obj) :=
  let e := checkInclusion (levyPresentation V δ) z
  let E := extension (levyPresentation V δ) z
  ∀ d A, V.Map d δ δ → highOffers V δ d A →
    ∀ K, (∀ j, V.mem j δ → E.app K (e.j (V.app ρ j)) = e.j (V.app d j)) →
      ∀ b, E.mem b E.omega → ∃ i x, E.mem i E.omega ∧ E.mem b i ∧ V.mem x δ ∧ V.mem x A ∧
        E.app F i = e.j (V.app ρ x) ∧
        ∀ j, E.mem j i → E.mem (E.app K (E.app F j)) (E.app K (E.app F i))

theorem moveReadback.offers {F : (extension (levyPresentation V δ) z).obj}
    (h : moveReadback V z ρ F) (r : Inaccessible V δ) : groundOffers V z ρ F :=
  fun _ _ v u => highOffers.generic r v u h


end IU13B2.Dyadic.InternalTree.Loom
