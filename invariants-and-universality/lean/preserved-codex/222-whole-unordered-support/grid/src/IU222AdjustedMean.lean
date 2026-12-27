import IU222Discount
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


open Directions
variable {G : M.obj} {x C E u v : Real M} {f g : Fn M}
    {J₀ L T₀ U₀ V₀ : N M → Real M → N M} {W : Stream M} {h : N M}

open IU863.Labels.Walsh Lean.Grind.OrderedRing
open Switch (nweight)
set_option maxHeartbeats 9000000
variable {W₀ : N M → N M → Real M → N M}

open Likelihood

def stake (P : Real M → Prop) (X Y : Real M → Real M) (d : N M) (g : Fn M)
    (z j : N M) (r : Real M) :=
  adj (pow d) z (risk P X Y 0 d g z j r) (actual P X Y 0 d z j r)

theorem stakeD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g) :
    Bank M (stake P X Y d g) :=
  fun z j r => adjD (Num.const _) z (riskD p x y 0 w z j r) (actualD p x y 0 d z j r)

theorem stake_bound (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (d : N M) (g : Fn M) (z j : N M) (r : Real M) :
    stake P X Y d g z j r ≤ weighted (pow d) (cubeScale z) :=
  adj_bound (pow_pos _) _ (rank_spec p x y (digitTests x) _ z _ r).2

theorem flat_mean (ad : AD M) (q : Region M Q) (e : IndexD M F)
    (h : ∀ r, F r ≤ b) (a : ∀ r, Q r → F r = c) :
    Under (layers F b Q) (timesCost c (units Q)) := by
  by_cases w : ∃ r, Q r
  · obtain ⟨r,l⟩ := w
    exact exact_under fun k => .inl (layers_constant e q (ll (.inl (a r l).symm) (h r)) a k)
  have t : Q = fun _ => False := funext fun _ => propext (iff_of_false (fun l => w ⟨_,l⟩) id)
  rw [t]
  exact exact_under fun k => ll (.inl ((layers_ad ad e b).empty k)) (zle _)

theorem stake_mean (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (w : Chart d g) (a : 0 < z) (q : Region M Q) (h : AtDepth P X Y (baseAt 0 d j) Q)
    (u : IndexD M F) (l : ∀ r, F r ≤ b) (c : N M)
    (v : ∀ r, Q r → F r = weighted c (stake P X Y d g z j r)) :
    Under (layers F b Q) (timesCost (weighted (cubeScale z) c) (units Q)) := by
  let J := page P X Y 0 d g z j
  have v₀ : Indices M J := pageD p x y 0 w z j
  apply palette_partition (layers_ad ad u b) (multiply_ad (units_ad ad) _) q h v₀
    (z:=z) (fun i r => (rank_spec p x y (digitTests x) _ z _ r).2)
    (fun i _ _ _ _ e l => rank_fixed e l) (pow d)
  intro D f t m r _ e
  let R := risk P X Y 0 d g z j r
  have g₀ (s) (d' : D s) : F s = weighted c (adj (pow d) z R (actual P X Y 0 d z j s)) := by
    rw [v s (m s d'),stake,risk_same p x y w (e s d')]
  by_cases l₀ : twice R ≤ Decode.square z
  · by_cases i : Vanishes D
    · exact (layers_below ad f u l l).trans (exact_under (fun k => by
        unfold timesCost; rw [(units_null f).mp i k,weighted_zero]; exact zle _))
    have t₀ := (rank_totals ad p x y f t w e).2
    have t₁ := (IU823FO.total _ _).resolve_right (fun e => i (self_mass_null f t₀ e))
    have d₀ := discount_bound c l₀ (sum_squares_bound v₀ r (pow_pos d) t₁)
    refine unscale a ((linear_integral ad p x y w f t e u l
      (c:=weighted c (weighted (pow d) (IU823FO.cut (Decode.square z) R))) ?_).trans (exact_under ?_))
    · intro s t; rw [g₀ s t,adj,ite_eq_left l₀,wt_assoc c]
    intro k; unfold multiply timesCost; rw [← wt_assoc z]; exact wt_monoL _ d₀
  apply flat_mean ad f u l
  intro s t; rw [g₀ s t,adj,ite_eq_right l₀,wt_comm]

end Stopping
end IU222FO.Decode
