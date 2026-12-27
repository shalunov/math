import IU222PenaltySum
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


theorem stopped_total (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (a z c : N M) (u : Indices M B) (w : ∀ i r, B i r ≤ b) (e : past P X Y o d B)
    (m : N M) :
    Under (layers (tally (reserve P X Y o d a z (halt X o d a c B)) m)
      (weighted m (weighted z b)) P) (timesCost (weighted z (plus c b)) (units P)) := by
  let H := halt X o d a c B
  have j : Indices M H := haltD x o d a c u
  have h (i r) : H i r ≤ b := ll (halt_le _ _ _ _ _ _ _ _) (w i r)
  have f : Indices M (spent X o d a H) := spentD x o d a j
  have l : ∀ i r, spent X o d a H i r ≤ b := fun i r => ll (off_le _ _ _) (h i r)
  have r := reserve_sum ad p x y a z j h (halt_past x a c u e) m
  have v := layers_below ad p (F:=tally (spent X o d a H) m)
    (fun r => tallyD f (Num.const _) r) (tally_bound f l m) (stopped_bound x o d a c u w m)
  refine r.trans ((v.scale z).trans (exact_under ?_))
  intro k; unfold timesCost; rw [wt_assoc]; exact refl _

def Danger (P : Real M → Prop) (X Y : Real M → Real M) (o d a z c q : N M)
    (B : N M → Real M → N M) (m : N M) (r : Real M) :=
  P r ∧ tally (spent X o d a B) m r ≤ c ∧ q ≤ tally (reserve P X Y o d a z B) m r

theorem stopped_penalty (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (a z c q : N M) (u : Indices M B) (w : ∀ i r, B i r ≤ b) (e : past P X Y o d B)
    (m : N M) :
    MassLE (Danger P X Y o d a z c q B m) P q (weighted z (plus c b)) := by
  let H := halt X o d a c B
  let R := reserve P X Y o d a z H
  have j : Indices M H := haltD x o d a c u
  have h (i r) : H i r ≤ b := ll (halt_le _ _ _ _ _ _ _ _) (w i r)
  have f : Indices M R := reserveD p x y o d a z j
  have s : Indices M (spent X o d a B) := spentD x o d a u
  have v : Indices M (reserve P X Y o d a z B) := reserveD p x y o d a z u
  let Q := fun r => P r ∧ q ≤ tally R m r
  have g : Region M Q := fun r => (p r).and ((Num.const _).le (tallyD f (Num.const _) r))
  have b₀ : Region M (Danger P X Y o d a z c q B m) := fun r =>
    (p r).and (((tallyD s (Num.const _) r).le (Num.const _)).and
      ((Num.const _).le (tallyD v (Num.const _) r)))
  have t := layer_markov ad p (J:=tally R m) (fun r => tallyD f (Num.const _) r)
    (tally_bound f (reserve_le p x y o d a z h) m) q
  apply mass_restrict b₀ g _ ((mass_iff_under g p _ _).mpr
    (t.trans (stopped_total ad p x y a z c u w e m)))
  rintro r ⟨r₀,r₁,r₂⟩
  refine ⟨r₀,ll r₂ (.inl (tally_agrees v f ?_))⟩
  intro i l
  have d₀ := ll (tally_mono s (.inr l) r) r₁
  unfold R H reserve bill halt
  rw [ite_eq_left d₀]

end Stopping
end IU222FO.Decode
