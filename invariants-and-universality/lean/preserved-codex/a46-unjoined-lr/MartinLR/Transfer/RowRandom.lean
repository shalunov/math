import MartinLR.Transfer.Rows
import RR.ModelLanePrice

/-! Uniform projection of the native relative test to any internal row. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes



namespace BitOrder
open RR.Internal.Joint (test)
variable {o : Fn M} {X : N M → Real M} {x y : Real M}

theorem access_lane (g : Accessible o X) (s : N M) :
    Accessible o (fun i => lane s (X i)) := by
  simpa only [Accessible,lane_bit,lo_cp,hi_cp] using
    (Computes.ap g (ident.left.pair ((kon s).pair ident.right)))

theorem random_lane (h : MartinLof y x) (s : N M) : MartinLof y (lane s x) := by
  let P := fun i r => stage (test y) (lo i) (hi i) (lane s r)
  let d := fun i => cp s (hi i)
  have g : Computes (bit y) d := (kon s).pair ident.right
  have b : Check (bit y) (fun z => P (lo z) (sample (hi z))) :=
    check_universal (accessSelf y) (access_lane (sampleAccess ident.right) s)
      ident.left.left ident.left.right
  obtain ⟨U,⟨f,e,v⟩,a⟩ := emit_decidable g (A:=P)
    (fun i => lane_local s (refl _) (stageL _ _ _)) b
    (P:=fun j i => j=lo i) (Check.eq ident.left ident.right.left)
  have q : Budget U := by
    intro j n
    let F := fun i r => stage (test y) j i (lane s r)
    have p : ChoiceDef M F := fun i r =>
      stageD (RV.const _) (Num.const _) i (laneD (Num.const _) r)
    have l (i) : Overt (F i) := (lane_local s (refl _) (stageL _ _ _)).overt
    have z (i) : Thin (F i) (S j) :=
      lane_stage s (stageR _ _ _) (stageL _ _ _)
        (RR.Internal.Reading.clopen_thin (stageR _ _ _) (stageL _ _ _) ((universal y).2.1 j i))
    have c := union_price p (fun u _ => stage_mono u _) l z
    apply clopen_price (stageR _ _ _) (stageL _ _ _)
    apply c.sub
    intro r w
    obtain ⟨i,rfl,t⟩ := (a j r).mp (stage_open _ w)
    exact ⟨_,t⟩
  obtain ⟨j,l⟩ := h f U e v q
  apply avoid_stage (j:=j)
  intro n u
  apply l
  exact (a j x).mpr ⟨cp j n,(lo_cp _ _).symm,by simpa only [P,lo_cp,hi_cp] using u⟩

end BitOrder
end MartinLR.Transfer
