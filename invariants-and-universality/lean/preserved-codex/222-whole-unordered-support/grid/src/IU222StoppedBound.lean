import IU222StoppingTime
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


theorem stopped_bound (x : SignalD M X) (o d a c : N M) (u : Indices M B)
    (h : ∀ j r, B j r ≤ b) (m : N M) (r : Real M) :
    tally (spent X o d a (halt X o d a c B)) m r ≤ plus c b := by
  let H := halt X o d a c B
  let J := spent X o d a B
  let K := spent X o d a H
  have v : Indices M J := spentD x o d a u
  have w : Indices M K := spentD x o d a (haltD x o d a c u)
  suffices tally K m r ≤ plus c b ∧ tally K m r ≤ tally J m r from this.1
  refine D.ind (r:=fun m => tally K m r ≤ plus c b ∧ tally K m r ≤ tally J m r) ?_ ?_ ?_ m
  · let i := Num.norm (V.root M)
    let y := tallyD w i (RV.const r)
    exact (y.le (Num.const _)).and (y.le (tallyD v i (RV.const _)))
  · rw [tally_zero w]; exact ⟨zle _,zle _⟩
  intro i e
  rw [tally_s w,tally_s v]
  by_cases p : tally J i r ≤ c
  · have j : K i r = J i r := by
      unfold K J H spent off halt
      rw [ite_eq_left p]
    rw [j]
    exact ⟨sum_mono (ll e.2 p) (ll (off_le _ _ _) (h i r)),sum_mono e.2 (refl _)⟩
  have j : K i r = 0 := by
    unfold K H spent off halt
    rw [ite_eq_right p]
    split <;> rfl
  rw [j,p0]
  exact ⟨e.1,ll e.2 (leP _ _)⟩

theorem layers_below (ad : AD M) (p : Region M P) (v : IndexD M F)
    (u : ∀ r, F r ≤ m) (e : ∀ r, F r ≤ b) :
    Under (layers F m P) (timesCost b (units P)) := by
  apply charge_partition (layers_ad ad v m) (multiply_ad (units_ad ad) b) p v
    (fun r _ => u r)
  intro i t
  let Q := fun r => P r ∧ F r = i
  have q : Region M Q := fun r => (p r).and ((v r).eq (Num.const _))
  apply exact_under
  intro k
  rw [layers_constant (P:=Q) v q t (fun _ h => h.2)]
  by_cases l : ∃ r, Q r
  · obtain ⟨r,_,h⟩ := l
    exact wt_monoL _ (ll (.inl h.symm) (e r))
  have a := (units_null q).mp (vacuous_null fun r z => l ⟨r,z⟩) k
  change weighted i (units Q k) ≤ weighted b (units Q k)
  rw [a,weighted_zero,weighted_zero]
  exact refl _

end Stopping
end IU222FO.Decode
