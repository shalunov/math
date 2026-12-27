import IU222StoppedBound
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


def reserve (P : Real M → Prop) (X Y : Real M → Real M) (o d a z : N M)
    (B : N M → Real M → N M) (j : N M) :=
  bill z (digitScore P X Y o d z j a) (B j)

theorem reserveD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d a z : N M) (u : Indices M B) : Indices M (reserve P X Y o d a z B) :=
  fun i r => weightedD ((Num.const z).cut
    (scoreD p x y o d (Num.const z) i (Num.const a) r)) (u i r)

theorem reserve_le (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d a z : N M) (w : ∀ i r, B i r ≤ b) (j : N M) (r : Real M) :
    reserve P X Y o d a z B j r ≤ weighted z b :=
  ll (wt_monoL _ (rest_le (rank_spec p x y (digitTests x) _ z _ r).2)) (wt_monoR _ (w j r))

theorem reserve_one (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (a z : N M) (u : Indices M B) (w : ∀ i r, B i r ≤ b) (e : past P X Y o d B) (j : N M) :
    Under (layers (reserve P X Y o d a z B j) (weighted z b) P)
      (timesCost z (layers (spent X o d a B j) b P)) := by
  have h : digitTest X (digitQuery o d j a) = Digit X o d j a := by
    simp only [digitTest,digitQuery,lo_cp,hi_cp]
  unfold spent
  rw [← h]
  exact penalty_charge ad p x y (digitTests x) _ _ _ (fun r => u (Num.const j) r) (w j) (e j)

theorem reserve_sum (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (a z : N M) (u : Indices M B) (w : ∀ i r, B i r ≤ b) (e : past P X Y o d B) (m : N M) :
    Under (layers (tally (reserve P X Y o d a z B) m) (weighted m (weighted z b)) P)
      (timesCost z (layers (tally (spent X o d a B) m) (weighted m b) P)) := by
  let K := spent X o d a B
  have g : Indices M K := spentD x o d a u
  have l : ∀ i r, K i r ≤ b := fun i r => ll (off_le _ _ _) (w i r)
  let F := fun i => layers (tally K i) (weighted i b) P
  have f : Tabulated M F :=
    fun i k => indexedLayersD p (tallyD g) (weightedD i (Num.const _)) i k
  apply tally_under ad p (reserveD p x y o d a z u) (reserve_le p x y o d a z w)
    (G:=fun j => layers (K j) b P) f z (reserve_one ad p x y a z u w e)
  intro i
  unfold F
  rw [wt_s,show tally K (S i) = (fun r => plus (tally K i r) (K i r)) from funext (tally_s g i)]
  exact layer_plus_rev ad p (fun r => tallyD g (Num.const _) r) (fun r => g (Num.const _) r)
    (fun r _ => tally_bound g l i r) (fun r _ => l i r)

end Stopping
end IU222FO.Decode
