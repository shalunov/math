import IU222WordSlices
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

def page (P : Real M → Prop) (X Y : Real M → Real M) (o d : N M) (g : Fn M)
    (z j i : N M) :=
  digitScore P X Y o d z j (g i)

theorem pageD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o : N M) (w : Chart d g) (z j : N M) : Indices M (page P X Y o d g z j) :=
  fun i r => scoreD p x y o d (Num.const _) (Num.const _) ((FnV.fixed w.1).call i) r

theorem tally_units (ad : AD M) (q : Region M Q) (e : Indices M B) (r : Real M) :
    Tabulated M (fun i => timesCost (tally B i r) (units Q)) :=
  fun i k => weightedD (tallyD e i (RV.const _))
    ((units_ad ad).code (P:=fun _ => Q) k (q (RV.view (V.last _))))

theorem rank_totals (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (q : Region M Q) (h : AtDepth P X Y (baseAt o d j) Q) (w : Chart d g)
    (e : ∀ s, Q s → ∀ i, i < pow d → page P X Y o d g z j i s = page P X Y o d g z j i r) :
    let t := tally (page P X Y o d g z j) (pow d) r
    MassLE Q Q z t ∧ MassLE Q Q t (plus z (pow d)) := by
  let F := page P X Y o d g z j
  have a : Indices M F := pageD p x y o w z j
  let R := words Q X o d j g
  let L := fun i => timesCost z (units (R i))
  let H := fun i => timesCost (tally F i r) (units Q)
  have t : Tabulated M L := words_table (multiply_ad (units_ad ad) z) q x o j w
  have b : Tabulated M H := tally_units ad q a r
  have l (i) (u : i < pow d) : SameCost (L (S i)) (addCost (L i)
      (timesCost z (testCost (digitTest X (digitQuery o d j (g i))) Q))) :=
    words_step (multiply_ad (units_ad ad) z) q x o j w u
  have v (i) : SameCost (H (S i)) (addCost (H i) (timesCost (F i r) (units Q))) := by
    apply exact_cost
    intro k; unfold H addCost timesCost; rw [tally_s a,wt_left_add]
  have l₀ (k) : L 0 k = 0 := words_zero (multiply_ad (units_ad ad) z) Q X o d j g k
  have h₀ (k) : H 0 k = 0 := by unfold H timesCost; rw [tally_zero a,wt_zero]
  have r₁ : Under (L (pow d)) (H (pow d)) := by
    apply prefix_compare t b (exact_under fun k => .inl ((l₀ k).trans (h₀ k).symm))
    intro i u ih
    exact (l _ u).1.trans ((ih.add (rank_upper ad p x y (digitTests x) q h
      (i:=digitQuery o d j (g i)) (b:=z) (a:=F i r) (fun _ g => e _ g i u))).trans (v i).2)
  let D₀ := fun i => addCost (L i) (timesCost i (units Q))
  have f : Tabulated M D₀ := fun i k => (t i k).add (weightedD i
    ((units_ad ad).code (P:=fun _ => Q) k (q (RV.view (V.last _)))))
  have r₂ : Under (H (pow d)) (D₀ (pow d)) := by
    apply prefix_compare b f (exact_under fun k => by rw [h₀]; exact zle _)
    intro i u ih
    refine (v i).1.trans ((ih.add (rank_lower ad p x y (digitTests x) q h
      (i:=digitQuery o d j (g i)) (b:=z) (a:=F i r) (fun _ g => e _ g i u))).trans ?_)
    refine (exact_under ?_).trans ((l _ u).2.add (under_refl (timesCost (S i) (units Q))))
    intro k
    unfold D₀ addCost timesCost
    rw [wt_s,add_swap]; exact refl _
  unfold D₀ L R at r₂
  unfold L R at r₁
  rw [words_all _ _ _ _ w] at r₁ r₂
  exact ⟨(mass_iff_under q q _ _).mpr r₁,(mass_iff_under q q _ _).mpr
    (r₂.trans (exact_under fun k => by unfold addCost timesCost; rw [wt_left_add]; exact refl _))⟩

end Stopping
end IU222FO.Decode
