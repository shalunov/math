import Directed.BillTail
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}
variable {R : N M → N M → Real M → Prop} {P₀ : N M → Prop} {Q₀ : N M → N M → Prop}
variable {G₀ : Real M → Real M} {g₀ : Fn M} {U₀ : N M → N M → Real M → Prop}

def Comparable (P Q : Track M) := ActiveTail P ∧ ActiveTail Q ∧ LimitedBill P Q

theorem Comparable.symm {P Q : Track M} (t : Comparable P Q) : Comparable Q P :=
  ⟨t.2.1,t.1,t.2.2.symm⟩

theorem Comparable.trans {P Q R : Track M} (t : Comparable P Q) (v : Comparable Q R) :
    Comparable P R :=
  ⟨t.1,v.2.1,LimitedBill.trans t.1 t.2.1 v.2.1 t.2.2 v.2.2⟩

theorem fiber_bill (ad : AD M) (a : MapD F) (b : MapD G₀)
    (d : Region M D) (h : RowsAt F D f R) (g : RowsAt G₀ D g₀ U₀)
    (v : ∀ x y, D x → D y → (F x = F y ↔ G₀ x = G₀ y))
    (r : ∀ j, j ≤ f j) (w : ∀ j, j ≤ g₀ j) :
    AE (fun x => D x → Comparable (pathTrack h x) (pathTrack g x)) := by
  apply (((active_path ad a d h).both (active_path ad b d g)).both
    (track_together ad a b d h g v r w)).mono
  rintro x ⟨⟨p,q⟩,t⟩ l
  exact ⟨p l,q l,(t l).limited (p l) (q l)⟩

theorem restricted_bill (ad : AD M) (a : MapD F) (d : Region M D)
    (h : RowsAt F universeSet f R) (g : RowsAt F D f U₀)
    (r : ∀ j, j ≤ f j) :
    AE (fun x => D x → Comparable (pathTrack h x) (pathTrack g x)) := by
  apply (((active_path ad a (univR M) h).both (active_path ad a d g)).both
    (restriction_law ad a (univR M) d h g r)).mono
  rintro x ⟨⟨p,q⟩,t⟩ l
  exact ⟨p trivial,q l,t trivial l⟩

theorem restrict_path (ad : AD M) (a : MapD F) (d : Region M D)
    (h : RowsAt F universeSet f R) (r : ∀ j, j ≤ f j) :
    ∃ (g : Fn M) (U : N M → N M → Real M → Prop) (w : RowsAt F D g U),
      (∀ j, j ≤ g j) ∧ AE (fun x => D x → Comparable (pathTrack h x) (pathTrack w x)) := by
  let T := fun _ : N M => F
  have t : FamilyD M T := fun _ x => a x
  obtain ⟨f',p,y⟩ := tight_exists ad t (S 0)
  obtain ⟨b,V,v⟩ := gate_exists ad d
  have u := gated_row p y (next _) v
  have e := raw_row p y.fits (next _)
  have g : RowsAt F universeSet (fun j => plus (span f' j) (b j)) (fun j => cell f' j 0) :=
    ⟨u.level,e.test,fun j i => (e.clopen j i).upward (leP _ _),e.disjoint,e.correct⟩
  have l (j) : j ≤ plus (span f' j) (b j) := ll (leP _ _) (leP _ _)
  refine ⟨_,_,u,l,?_⟩
  have c := fiber_bill ad a a (univR M) h g (fun _ _ _ _ => Iff.rfl) r l
  exact (c.both (restricted_bill ad a d g u l)).mono fun _ z w => (z.1 trivial).trans (z.2 w)

end Predictor

end Directed
