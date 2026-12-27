import IU222MaskCosts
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

def guide (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (J : N M → Real M → N M) (o d : N M) (L : N M → Real M → N M) (s : Real M)
    (z j : N M) (r : Real M) :=
  sampleStream k f G E n J o d L s (L (label k f r) (residual k r)) z j

theorem guideD (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M J₀)
    (o d : N M) (e : Indices M L) (s : Real M) : Bank M (guide k f G E n J₀ o d L s) :=
  fun z j r => sample_array y G E n t o d e s (e (labelD y r) (residualD k r)) z j

theorem guide_range (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M J₀)
    (o d : N M) (L : N M → Real M → N M) (s : Real M) (z j : N M) (r : Real M) :
    guide k f G E n J₀ o d L s z j r ≤ z :=
  Switch.bounded y G E n t o d (tag 1) z s _ j

def KnownLabel (J L : N M → Real M → N M) :=
  ∀ i r j s, J i r = J j s → L i r = L j s

theorem guide_known (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (o d : N M) (e : KnownLabel J₀ L) (s : Real M) (z j : N M) (r u : Real M)
    (v : picked k f G J₀ r = picked k f G J₀ u) :
    guide k f G E n J₀ o d L s z j r = guide k f G E n J₀ o d L s z j u := by
  unfold picked observe received at v
  unfold guide
  rw [e _ _ _ _ (record_eq v).2]

theorem three_labels (T U V : N M → Real M → N M) :
    KnownLabel (slots T U V) T ∧ KnownLabel (slots T U V) U ∧ KnownLabel (slots T U V) V := by
  refine ⟨fun _ _ _ _ h => ?_,fun _ _ _ _ h => ?_,fun _ _ _ _ h => ?_⟩
  · simpa only [slots,lo_cp] using congrArg lo h
  · simpa only [slots,hi_cp,lo_cp] using congrArg (fun i => lo (hi i)) h
  simpa only [slots,hi_cp] using congrArg (fun i => hi (hi i)) h

theorem guide_at (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (J : N M → Real M → N M)
    (o d : N M) (L : N M → Real M → N M) (s : Real M) (z j : N M) (r : Real M)
    (l : i < pow k) :
    guide k f G E n J o d L s z j (install (f i) r) =
      sampleStream k f G E n J o d L s (L i r) z j := by
  rw [guide,(chart_install y l r).1,(chart_install y l r).2]

end Stopping
end IU222FO.Decode
