import IU222Centered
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

theorem observed_upgrade (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d a : N M) (u : Bank M W₀) (e : Smooth W₀)
    (w : Capped (observed P X Y o d a W₀) q r) (v : m < z) :
    observed P X Y o d a W₀ z m r ≤ weighted (plus (twice q) (eight M)) (Decode.square z) := by
  obtain ⟨b,h⟩ := w m
  let l := plus b z
  let R := fun t => Realized P X Y o d a t (W₀ t)
  have k (t) : Indices M (R t) := spentD x o d a (strainD p x y o d a t (u.row t))
  have t : weighted (tally (R z) m r) (Decode.square l) ≤
      plus (weighted (tally (R l) m r) (twice (Decode.square z)))
        (weighted m (weighted (eight M) (Decode.square l))) := by
    apply tally_scale (k z) (k l)
    intro i _
    by_cases s : Digit X o d i a r
    · unfold R Realized spent off; rw [ite_eq_left s,wt_zero]; exact zle _
    unfold R Realized spent off
    rw [ite_eq_right s,ite_eq_right s]
    exact strain_scale p x y _ _ _ _ _ e (llt (zle _) v) (leQ _ _)
  have j := llt (zle m) v
  have g := tll j (leQ b z)
  have f : tally (R l) m r ≤ weighted q (Decode.square l) := h l (leP _ _)
  have a₀ := nle.mpr (ll t (sum_mono (wt_monoL _ f)
    (wt_monoL (weighted (eight M) (Decode.square l)) (show m ≤ Decode.square z by
      apply ll (.inr v); exact ll (.inl (wt_one z).symm) (wt_monoR z (Sle.mpr j))))))
  apply cancel_right (wt_positive g g)
  change weighted (tally (R z) m r) (Decode.square l) ≤ _
  apply nle.mp
  simp only [l,nweight,nadd,twice,Decode.square] at a₀ ⊢
  grind

theorem uniform_debit (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o : N M) (w : Chart d g) (u : Bank M W₀) (e : Smooth W₀)
    (h : ∀ a, Level d a → ∃ c, Capped (observed P X Y o d a W₀) c r) :
    ∃ c, ∀ i, i < pow d → ∀ m z, m < z →
      observed P X Y o d (g i) W₀ z m r ≤ weighted c (Decode.square z) := by
  have f : SeqDef M (fun i c => Capped (observed P X Y o d (g i) W₀) c r) :=
    fun i c => cappedBundleD (R₀:=fun a => observed P X Y o d a W₀) (bundle_debit p x y o d u)
      ((FnV.fixed w.1).call i) c (RV.const _)
  obtain ⟨q,v⟩ := finite_ceiling f (by
    intro i a b t l m
    obtain ⟨j,k⟩ := l m
    exact ⟨j,fun _ e => ll (k _ e) (wt_monoL _ t)⟩) (pow d) (fun i k => h _ (w.2.has k))
  exact ⟨_,fun i l _ _ t => observed_upgrade p x y o d _ u e (v i l) t⟩

end Stopping
end IU222FO.Decode
