import Inverse.Meet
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

def top (B P Z : Real M) := join B (join P Z)
def cutAt (B P Z : Real M) (i : N M) := join B (share P Z i)

theorem cutAt_le (B P Z : Real M) (i : N M) : TLe (cutAt B P Z i) (top B P Z) :=
  join_le (join_l _ _) ((share_le (join_l _ _) (join_r _ _) _).trans (join_r _ _))

theorem presentation (B P Z : Real M) (u : i ≠ j) :
    degree (join (cutAt B P Z i) (share P Z j)) = degree (top B P Z) := by
  apply (degree_eq _ _).mpr
  exact ⟨join_le (cutAt_le _ _ _ _) ((join_r _ _).trans (cutAt_le B P Z j)),
    join_le ((join_l _ _).trans (join_l _ _)) (rejoin u
      ((join_r _ _).trans (join_l _ _)) (join_r _ _))⟩

theorem mask_join (B P Z : Real M) (u : i ≠ j) :
    degree (join (cutAt B P Z i) (cutAt B P Z j)) = degree (top B P Z) := by
  apply (degree_eq _ _).mpr
  exact ⟨join_le (cutAt_le _ _ _ _) (cutAt_le _ _ _ _),
    join_le ((join_l _ _).trans (join_l _ _)) (rejoin u
      ((join_r _ _).trans (join_l _ _)) ((join_r _ _).trans (join_r _ _)))⟩

/-- A single direction of relative genericity suffices for the actual
meet. The shared real below the two cuts is arbitrary. -/
theorem mask_meet (d : OneGeneric (cutAt B P Z i) (share P Z j)) :
    glb (cutAt B P Z i) (cutAt B P Z j) B :=
  ⟨join_l _ _,join_l _ _,fun _ v w => eliminate_generic d (join_l _ _) v w⟩

theorem mask_proper (d : OneGeneric (cutAt B P Z i) (share P Z j)) :
    ¬ TLe (top B P Z) (cutAt B P Z i) :=
  fun p => generic_strict d ((join_r _ _).trans ((cutAt_le B P Z j).trans p))

/-- The local row construction takes category inputs at the actual
presentations. It assumes no Turing-degree joins, meets, distinctness,
row codes, cuts, or hidden recovery beyond the supplied presentations. -/
theorem build_row (ad : AD M) (v : TLe Q B)
    (p : OneGeneric B (join P Z))
    (d : ∀ i j, i ≠ j → OneGeneric (cutAt B P Z i) (share P Z j))
    (h : hidden B (join P Z) (top B P Z))
    (u : ∀ i, hidden (cutAt B P Z i) (share P Z (S i)) (top B P Z)) :
    ∃ D₀, Row Q (top B P Z) B D₀ ∧ ∀ i, entry M D₀ i = cutAt B P Z i := by
  have b : KCut Q (top B P Z) B := ⟨v,join_l _ _,
    fun x => generic_strict p ((join_r _ _).trans x),_,_,rfl,rfl,p,h⟩
  have a (i) : KCut Q (top B P Z) (cutAt B P Z i) :=
    ⟨v.trans (join_l _ _),cutAt_le _ _ _ _,mask_proper (d i _ (ne_of_lt (next _))),
      _,_,rfl,presentation _ _ _ (ne_of_lt (next _)),d _ _ (ne_of_lt (next _)),u i⟩
  have t : ChoiceDef M (fun i x => x = cutAt B P Z i) :=
    fun i x => Representation.eqD x ((RV.const B).join (shareD (RV.const P) (RV.const Z) i))
  obtain ⟨D₀,r⟩ := real_choice ad (P:=fun i x => x = cutAt B P Z i) t (fun _ => ⟨_,rfl⟩)
  refine ⟨D₀,⟨b,fun i => ?_,fun i j e => ?_⟩,r⟩
  · rw [r i]; exact a i
  rw [r i,r j]
  exact ⟨mask_join _ _ _ e,mask_meet (d _ _ e)⟩

end Inverse
