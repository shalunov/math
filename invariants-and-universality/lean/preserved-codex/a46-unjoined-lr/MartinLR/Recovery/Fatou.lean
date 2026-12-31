import MartinLR.Recovery.Vanishing
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

open Listing.Lottery.Shift
variable {h : Real M}

theorem lift_address (k : N M) (h x : Real M) :
    liftIndex k h (address (depth k) x) = address (depth k) (insert h x) := by
  have a := addr_agree (address_point (addr_lt (depth k) x))
  obtain ⟨e,b⟩ := split_agree a
  exact address_eq (Listing.Lottery.Shift.Energy.join_agree (join_window e (fun _ _ => rfl)) b)

/-- Liminf bound for a sequence with a cofinal family of upper prices. -/
theorem liminf_price (ad : AD M) (a : ChoiceDef M F)
    (p : ∀ r, ∃ k, r ≤ k ∧ Thin (F k) (S j)) :
    Thin (fun z => Later fun k => F k z) j := by
  let T := fun r z => ∀ k, r ≤ k → F k z
  have t : ChoiceDef M T := by
    intro Γ A I X r x
    apply D.allN
    let k := Num.norm (V.last A)
    exact (r.up.le k).imp (a k x.up)
  have v : nested T := fun u z b k l => b k (ll u l)
  apply exhaustion ad t v
  intro r
  obtain ⟨k,l,b⟩ := p r
  exact b.sub fun z e => e k l

def Bill (H : N M → Real M → N M → Fn M) (y h : Real M) (n k : N M) (z : Real M) :=
  address (depth k) (oddPart z) <
    H n y (depth k) (address (depth k) (insert h (evenPart z)))

theorem billD (a : GridDef H) (y : RV A Y) (h : Real M) (n : Num A I)
    (k : Num A J) (z : RV A X) :
    D A (fun t => Bill H (Y t) h (I t) (J t) (X t)) :=
  (addressD (depthD k) (oddD z)).lt ((a n y (depthD k)).call
    (addressD (depthD k) (insertD (RV.const _) (evenD z))))

def VertexBill (H : N M → Real M → N M → Fn M) (y h : Real M) (n : N M) (z : Real M) :=
  Later fun k => Bill H y h n k z

theorem vertexBillD (a : GridDef H) (y : RV A Y) (h : Real M) (n : Num A I) (z : RV A X) :
    D A (fun t => VertexBill H (Y t) h (I t) (X t)) := by
  apply D.exN
  apply D.allN
  let k := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.le k).imp (billD a y.up.up h n.up.up k z.up.up)

theorem vertexBill_price (ad : AD M) (a : GridDef H) (p : Low H y h (S j) n) :
    Thin (VertexBill H y h n) j := by
  apply liminf_price ad (F:=Bill H y h n)
    (fun k z => billD a (RV.const _) _ (Num.const _) k z)
  intro r
  obtain ⟨k,u,l⟩ := p r
  let q := depth k
  let f := fiberWeights k h (H n y q)
  have e : stretch (accum f (pow q)) (S j) ≤ stretch (pow q) q := by
    apply ll (stretch_mono _ (fiber_count (coord_in a n y q) k h))
    rw [stretch_swap]
    apply ll (stretch_mono k l)
    rw [scaled_pow,units_vertex]
    exact refl _
  refine ⟨k,u,(under_price (fiber_in (coord_in a _ _ _) k h) (refl q) e).sub ?_⟩
  intro z v
  rw [Under,fiberWeights,lift_address]
  exact v

end MartinLR.Recovery.Hidden
