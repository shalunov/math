import MartinLR.Letter
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Rates
open Classical Computes
open FirstJump.Coding.Internal (v vd vD vdD Clock pos limit_local agree_limit clock)
open FirstJump.Majorants.Internal
open FirstJump.Internal.Shifted (tables join_window)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution Hyp MartinLR.Signed
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M} {a b d e i j n q g w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f : Fn M} {K₀ : Real M} {v₀ : Full K₀} {J₀ : Weighted.Catalog x}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open Weighted (Process Ordering outcome leafOrder projected scaledHist)
variable {A B : N M} {c : Coins A} {b₀ : Coins B} {G : Real M → N M} {H : Process M}
open Weighted (aligned keyAt Catalog dataRow)
open FirstJump.Coding.Internal (wordsD stage_local)
variable {I₁ I₂ I₃ I₄ I₅ : Γ → N M}
open FirstJump.Minima.Internal (accessSelf)
open Rounding (distance)
open MartinLR.Tables MartinLR.Recovery.Hidden
open FirstJump.Internal.Shifted (AE)
open RR.Internal.Reading
variable {d' k' L : N M} {T R : Fn M} {I₆ I₇ : Γ → N M}

variable {I₈ I₉ : Γ → N M}

theorem from_all (h : Data F v₀ E i u β Δ) (a : Clock f)
    (l₀ : l ≤ L) (p : ∀ g, g < orderLimit n → ∃ z, Fine Δ f e m n l g d k d' z) :
    ∃ z, ∀ k', z ≤ k' → Nearby Δ f e m n l d k d' k' L := by
  obtain ⟨z,c⟩ := finite_bound
    (P:=fun g t => Fine Δ f e m n l g d k d' t)
    (fun g v => fineD h a e n l (RV.const m) g (Num.const d) (Num.const k) (Num.const d') v)
    (fun _ _ _ b w _ r => w _ (ll b r)) _ p
  refine ⟨plus z (rateAt f d k l),fun k' v => ?_⟩
  have t : rateAt f d k l ≤ rateAt f d' k' l := ll (leQ _ _) (ll v (leP _ _))
  obtain ⟨w,W⟩ := apart (monoL (depth f d' k') l₀)
  have b : sizeAt f d' k' L = plus (sizeAt f d' k' l) w := W
  have j : rateAt f d' k' L = plus (rateAt f d' k' l) w := by
    unfold rateAt; rw [b,add_assoc]
  unfold Nearby
  dsimp only
  rw [j]
  refine ⟨ll t (leP _ _),fun x r g u => ?_⟩
  rw [same_law h a w b]
  exact expand_error t (c g u k' (ll (leP _ _) v) x r) w

theorem temporal (h : Data F v₀ E i u β Δ) (a : Clock f)
    (p : ∀ g, g < orderLimit n → Steady Δ f e n l g m) :
    ∃ t, Temporal Δ f e m (cp n l) t := by
  obtain ⟨t,v⟩ := finite_bound
    (P:=fun g t => FromStage Δ f e m n l g t)
    (fun g t => fromStageD h a e n l (RV.const m) g t)
    (fun _ _ _ b y _ z => y _ (ll b z)) _ p
  refine ⟨t,fun d c => ?_⟩
  obtain ⟨q,w⟩ := finite_bound
    (P:=fun g q => FromGrid Δ f e m n l g d q)
    (fun g q => fromGridD h a e n l (RV.const m) g (Num.const d) q)
    (fun _ _ _ b y _ z => y _ (ll b z)) _ (fun g u => v g u d c)
  refine ⟨q,fun k l₀ => ?_⟩
  unfold AllLater
  rw [lo_cp,hi_cp]
  exact fun d' u _ s => from_all h a s (fun g v => w g v k l₀ d' u)

theorem temporal_ae (ad : AD M) (h : Data F v₀ E i u β Δ) (a : Clock f)
    (p : ∀ g, g < orderLimit n → AE (Steady Δ f e n l g)) :
    AE (fun m => ∃ t, Temporal Δ f e m (cp n l) t) := by
  have z : AE (fun m => ∀ g, g < orderLimit n → Steady Δ f e n l g m) := by
    apply ae_all (F:=fun g m => g < orderLimit n → Steady Δ f e n l g m) ad
    · exact fun g m => (g.lt (Num.const _)).imp (steadyD h a e n l g m)
    intro g
    by_cases y : g < orderLimit n
    · exact (p _ y).mono fun _ v _ => v
    exact (FirstJump.Internal.Shifted.random_ae E).mono fun _ _ v => (y v).elim
  exact z.mono fun _ v => temporal h a v

end MartinLR.Rates
