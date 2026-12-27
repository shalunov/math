import IU222RankTotals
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

def normalized (P : Real M → Prop) (X Y : Real M → Real M) (o d : N M)
    (g : Fn M) (z j : N M) (r : Real M) :=
  let v := tally (page P X Y o d g z j) (pow d) r
  z ≤ v ∧ v ≤ plus z (pow d)

theorem normD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o : N M) (w : Chart d g) {z j : Γ → N M} {r : Γ → Real M}
    (a : Num A z) (b : Num A j) (e : RV A r) :
    D A (fun t => normalized P X Y o d g (z t) (j t) (r t)) := by
  have v : Bundle M (page P X Y o d g) := fun z j i r =>
    scoreD p x y o d z j ((FnV.fixed w.1).call i) r
  have t := v.sum a b (Num.const (pow d)) e
  exact (a.le t).and (t.le (a.add (Num.const _)))

theorem norm_at (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o : N M) (w : Chart d g) (z j : N M) :
    AE M (fun r => P r → normalized P X Y o d g z j r) := by
  let Q := fun r => P r ∧ ¬ normalized P X Y o d g z j r
  have q : Region M Q := fun r =>
    (p r).and (normD p x y o w (Num.const _) (Num.const _) r).neg
  let F := page P X Y o d g z j
  have h : AtDepth P X Y (baseAt o d j) Q := by
    refine ⟨fun _ => And.left, fun r s a b e t => ?_⟩
    have c : ∀ i, F i r = F i s := fun _ => rank_fixed e t
    have l : tally F (pow d) r = tally F (pow d) s := by
      unfold tally
      simp only [c]
    unfold Q normalized
    rw [l]; simp [a,b,F]
  have e : Under (timesCost 1 (units Q)) (timesCost 0 (units Q)) := by
    apply palette_partition (multiply_ad (units_ad ad) 1) (multiply_ad (units_ad ad) 0)
      q h (pageD p x y o w z j) (z:=z)
      (fun i r => (rank_spec p x y (digitTests x) _ z _ r).2)
      (fun i _ _ _ _ e l => rank_fixed e l) (pow d)
    intro D c t v r a b
    obtain ⟨l,u⟩ := rank_totals ad p x y c t w b
    by_cases g : Vanishes D
    · exact exact_under fun k => by unfold multiply timesCost; rw [(units_null c).mp g k,weighted_zero]; exact zle _
    exact ((v r a).2 ⟨(total _ _).resolve_right fun e => g (self_mass_null c l e),
      (total _ _).resolve_right fun e => g (self_mass_null c u e)⟩).elim
  have v := self_mass_null q ((mass_iff_under q q _ _).mpr e) (next 0)
  apply (raw_law ad (fun r => (p r).imp (normD p x y o w (Num.const _) (Num.const _) r))).mpr
  exact fun k => (v k).sub (fun _ => not_imp.mp)

def Normal (P : Real M → Prop) (X Y : Real M → Real M) (o d : N M)
    (g : Fn M) (r : Real M) := P r → ∀ z j, normalized P X Y o d g z j r

theorem normalD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o : N M) (w : Chart d g) : Region M (Normal P X Y o d g) := by
  intro Γ A r v
  exact (p v).imp (D.allN (D.allN (normD p x y o w
    (Num.norm (V.last A)).up (Num.norm (V.last A.up)) v.up.up)))

theorem normalized_ae (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o : N M) (w : Chart d g) : AE M (Normal P X Y o d g) := by
  let Q := fun i r => P r → normalized P X Y o d g (lo i) (hi i) r
  have q : ChoiceDef M Q := fun i r => (p r).imp (normD p x y o w i.lo i.hi r)
  apply (codes_ae ad q (fun _ => norm_at ad p x y o w _ _)).imp
  intro r h a z j
  simpa only [lo_cp,hi_cp] using h (cp z j) a

end Stopping
end IU222FO.Decode
