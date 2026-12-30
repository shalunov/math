import FirstJump.Internal.Estimates.Gate
import FirstJump.Internal.Estimates.Cover
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}
variable {T Z : Real M → Real M} {t : Frame M} {q : Selector M}
  {n d k : N M} {x : Real M} {a : Dyad M}
open FirstJump.Scalar.Internal FirstJump.Majorants.Internal
variable {G : Real M → Fn M} {β : Real M → Real M} {row lev : Fn M}
  {E X Y W : Real M} {ℓ : N M}
open RR.Internal RR.Internal.Cubical

variable {r m j : N M}
open FirstJump.Coding.Internal (plan)

open FirstJump.PackedInternal (read selected exponent selected_iff)
open FirstJump.Internal.Shifted (Selection tables chartRow chartRow_in lev_chartRow)
open FirstJump.SlackInternal (two)
variable {F : Real M → M.obj} {f C τ μ : Real M → Real M}
  {p a z : N M} {I : Γ → N M} {B : Real M}


theorem loss_eq (a n p d : N M) :
    plus (lo a) (lossIndex d p) = plus two
      (exponent p (Cyl (IU8114.sample (hi d)) (lo (hi d))) (cp n a)) := by
  rw [lossIndex,PackedInternal.exponent,hi_cp,Cyl,lo_tab,←add_assoc,comm (lo a) two]
  simp only [add_assoc]

theorem key_lower (h : Selection F E d f β C τ μ) :
    EstimateReceiver.Lower (keys E β C d) (L2.grid (tables C) (chartRow d))
      (L2.selected_event β C d) (IU8114.sample (hi d)) (lo (hi d)) := by
  intro ℓ _ X k x z v n a j i u
  obtain ⟨p,b,t,m,g⟩ := (key_spec _ _ _ _ _ _ _ _ _ _ _ _).mp u
  obtain ⟨rfl,rfl⟩ := cp_inj p
  let q := asSelector a b
  have e := g z (fun _ _ => rfl) v x
  have l := repack (P:=scoredEvent E β C d n q x z) e (lo (hi d))
  have w : q.k = lo a := rfl
  rw [show (asSelector a b).k = lo a from w,loss_eq a n] at l
  obtain ⟨W,z',r⟩ := observation_cover _ _ l
  refine ⟨W,fun r t' s u' _ pr a' w' => z' _
    ⟨r,t',s,u',rfl,covered_target h n a b t x z r t' s u' pr a' w'⟩,r⟩

/-- Quantitative conditions for the exact internal recovery theorem.
All model parameters are supplied by the genuine Shifted selection. -/
theorem for_receiver (ad : AD M) (h : Selection F E d f β C τ μ) :
    ∃ K : RecoveryInternal.Cuts M, RecoveryInternal.Defined K ∧
      RecoveryInternal.OpenCuts K ∧
      EstimateReceiver.Lower K (L2.grid (tables C) (chartRow d))
        (L2.selected_event β C d) (IU8114.sample (hi d)) (lo (hi d)) ∧
      EstimateReceiver.Exterior K ∧ EstimateReceiver.Separation K :=
  ⟨keys E β C d,key_def h,key_open _ _ _ _,key_lower h,key_outside _ _ _ _,
    key_separation ad h⟩

theorem coded_receiver (ad : AD M) (h : Selection F E d f β C τ μ) :
    ∃ K : RecoveryInternal.Cuts M, ∃ W : Real M,
      RecoveryInternal.CutTable K W ∧ RecoveryInternal.Defined K ∧
      RecoveryInternal.OpenCuts K ∧
      EstimateReceiver.Lower K (L2.grid (tables C) (chartRow d))
        (L2.selected_event β C d) (IU8114.sample (hi d)) (lo (hi d)) ∧
      EstimateReceiver.Exterior K ∧ EstimateReceiver.Separation K := by
  obtain ⟨K,t,u,v⟩ := for_receiver ad h
  obtain ⟨W,e⟩ := RecoveryInternal.code_cuts t
  exact ⟨K,W,e,t,u,v⟩

end FirstJump.Internal.Estimates
