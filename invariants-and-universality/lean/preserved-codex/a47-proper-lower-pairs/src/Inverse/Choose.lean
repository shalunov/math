import Inverse.Pullback
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {F : Real M → Real M → Prop}

/-- One code suffices to read some witness on almost every input.
This uses only the existing closed pieces of 8.2.1 in IU823FO. -/
theorem fairChoice (ad : AD M) (d : BiRegion M F) (h : ∀ x, ∃ y, F x y) :
    ∃ c, AE (fun x => ∃ y, F x y ∧ TLe y (join c x)) := by
  let P := fun z => ∃ x y, z = M.ordered (Real.v x) (Real.v (graphName y)) ∧ F x y
  have v : D (base M) P := by
    apply D.exR
    apply D.exR
    let x := (RV.view (IU823FO.V.last (base M))).up
    let y := RV.view (IU823FO.V.last (base M).up)
    exact ((IU823FO.V.root M).up.up.eq (x.v.ord (graphNameD y).v)).and (d x y)
  obtain ⟨R,l⟩ := sep (M.power (M.power (M.power M.omega))) v
  have totalR : Total M R := by
    intro x
    obtain ⟨y,t⟩ := h x
    exact ⟨graphName y,(l _).mpr ⟨pair_bound ((M.power_spec _ _).mpr x.sub)
      ((M.power_spec _ _).mpr (graphName y).sub),x,y,rfl,t⟩⟩
  obtain ⟨G,g⟩ := best_pieces ad R
  obtain ⟨H,u⟩ := choose_bits ad (fun i => (g i).1)
  refine ⟨bankTape M H,?_⟩
  intro k
  apply (thin_residual ad totalR g k).sub
  intro x z
  apply Classical.byContradiction
  intro b
  obtain ⟨i,w,_⟩ := active_exists b
  obtain ⟨m,a,p⟩ := u i x w
  obtain ⟨x',y,e,q⟩ := ((l _).mp a).2
  obtain ⟨s,t⟩ := op_inj (M:=M) e
  rw [←Real.ext s] at q
  rw [Real.ext t] at p
  exact z ⟨y,q,readGraph ((bank_le H i).trans (join_l _ _)) (join_r _ _) p⟩

def upperSet (F : Real M → Real M → Prop) (X Y : Real M) :=
  ∀ Z, TLe Y Z → F X Z

theorem upperSetD (a : BiRegion M F) : BiRegion M (upperSet F) := by
  intro Γ A X Y u v
  apply allR
  let z := RV.view (IU823FO.V.last A)
  exact (D.TLe v.up z).imp (a u.up z)

theorem fairBound (ad : AD M) (d : BiRegion M F) (h : AE (fun x => OnCone (F x))) :
    ∃ c, AE (fun x => upperSet F x (join c x)) := by
  let G := fun x y => (∃ z, upperSet F x z) → upperSet F x y
  have p : BiRegion M G := by
    intro Γ A x y r v
    apply D.imp _ (upperSetD d r v)
    apply D.exR
    exact upperSetD d r.up (RV.view (IU823FO.V.last A))
  have q (x) : ∃ y, G x y := by
    by_cases k : ∃ z, upperSet F x z
    · exact ⟨k.choose,fun _ => k.choose_spec⟩
    exact ⟨x,fun z => (k z).elim⟩
  obtain ⟨c,f⟩ := fairChoice ad p q
  refine ⟨c,(f.both h).mono ?_⟩
  rintro x ⟨⟨y,u,v⟩,s⟩ z b
  exact u s z (v.trans b)

end Inverse
