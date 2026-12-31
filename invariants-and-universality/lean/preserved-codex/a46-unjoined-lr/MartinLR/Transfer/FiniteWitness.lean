import MartinLR.Transfer.CellOracle
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
open Visits Visits.Test MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk RR.Internal
namespace CDF.Kernel.Mesh
variable {a b h n k d i r j l x y z w o θ m : Fn M} {F : N M → Fn M}
variable {Y R Z : N M → Real M} {E : N M → N M → Prop} {S' : N M → Prop}

theorem witnessPC (s : Check o S') (h' : Computes o h) (n' : Computes o n)
    (d' : Computes o d) (e : Register.Property o E) (k' : Computes o k) (w' : Computes o w)
    (r : Accessible o R) (u : Accessible o Y) (v : Accessible o Z) :
    Check o (fun t => Witness (S' t) (h t) (n t) (d t) (E t) (k t) (w t) (R t) (Y t) (Z t)) :=
  (meshPC h' n' (upPC e (countPC n' h') d') r u k').both
    ((meshPC h' n' (downPC e (countPC n' h') d') r v k').both
      ((e.get (Register.packPC n' h' u)).both ((e.get (Register.packPC n' h' v)).neg.both
        (Check.eq (s.choose (Register.packPC (n'.add k') h' u) (Register.packPC (n'.add k') h' v)) w'))))

theorem witness_keep {h n d k w : N M} {R Y Z R' Y' Z' : Real M} {s : Prop} {E : N M → Prop}
    (r : Agree R R' (cp h (n+k))) (u : Agree Y Y' (cp h (n+k))) (v : Agree Z Z' (cp h (n+k)))
    (t : Witness s h n d E k w R Y Z) : Witness s h n d E k w R' Y' Z' := by
  have a := local_pack u
  have b := local_pack v
  have y : pack n Y h=pack n Y' h := by rw [←project n k Y h,←project n k Y' h,a]
  have z : pack n Z h=pack n Z' h := by rw [←project n k Z h,←project n k Z' h,b]
  exact ⟨keep r u t.1,keep r v t.2.1,y ▸ t.2.2.1,z ▸ t.2.2.2.1,by rw [←a,←b];exact t.2.2.2.2⟩

theorem finite_iff (s : Prop) (h n d : N M) (E : N M → Prop) (k w : N M) :
    let t := S (lastWord (cp h (n+k)))
    Seen s h n d E k w ↔ ∃ i, i<t ∧ ∃ j, j<t ∧ ∃ l, l<t ∧
      Witness s h n d E k w (sample i) (sample j) (sample l) := by
  intro t
  let a := cp h (n+k)
  have b (R : Real M) : Cyl R a<t := ltS.mpr (level_le _ _ ⟨R,rfl⟩)
  constructor
  · rintro ⟨R,Y,Z,p⟩
    exact ⟨_,b R,_,b Y,_,b Z,witness_keep (agreeCyl (sample_mem _)) (agreeCyl (sample_mem _))
      (agreeCyl (sample_mem _)) p⟩
  rintro ⟨_,_,_,_,_,_,p⟩
  exact ⟨_,_,_,p⟩

theorem seenPC (s : Check o S') (h' : Computes o h) (n' : Computes o n)
    (d' : Computes o d) (e : Register.Property o E) (k' : Computes o k) (w' : Computes o w) :
    Check o (fun t => Seen (S' t) (h t) (n t) (d t) (E t) (k t) (w t)) := by
  let u := (lastWordPC (h'.pair (n'.add k'))).succ
  apply Check.congr _ fun _ => (finite_iff _ _ _ _ _ _ _).symm
  apply checkSome _ u
  apply checkSome _ (u.ap ident.left)
  apply checkSome _ (u.ap ident.left.left)
  let a := ident.left.left.left (o:=o)
  exact witnessPC (s.pre a) (h'.ap a) (n'.ap a) (d'.ap a) (e.pre a) (k'.ap a) (w'.ap a)
    (sampleAccess ident.left.left.right) (sampleAccess ident.left.right) (sampleAccess ident.right)

end CDF.Kernel.Mesh
end MartinLR.Transfer
