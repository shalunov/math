import IU222ActualGuide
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

def debit (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (J : N M → Real M → N M) (o d : N M) (L : N M → Real M → N M) (s : Real M)
    (a : N M) :=
  observed (Domain k f n E) (residual k) (picked k f G J) o d a (guide k f G E n J o d L s)

def due (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (J : N M → Real M → N M) (o d : N M) (L : N M → Real M → N M) (s : Real M)
    (a : N M) :=
  charged (Domain k f n E) (residual k) (picked k f G J) o d a (guide k f G E n J o d L s)

theorem tracked_cap (y : Chart k f) (p : Chart d g)
    (l : i < pow k) (v : a ≠ digitWord o d j r)
    (z : N M) :
    let W := sampleStream k f G E n J₀ o d L s (L i r)
    let R := Realized (Domain k f n E) (residual k) (picked k f G J₀) o d a z
      (guide k f G E n J₀ o d L s z)
    Level d a → ∃ b, b < pow d ∧
      costTable k f G E n J₀ o d g r i W z b j = R j (install (f i) r) := by
  intro W R h
  obtain ⟨b,q,w,u⟩ := other_word p h (Ne.symm v)
  refine ⟨b,q,?_⟩
  unfold R Realized spent off strain Digit
  rw [(chart_install y l r).2,ite_eq_right (Ne.symm v),guide_at y _ _ _ _ _ _ _ _ _ _ _ l]
  rw [costTable,ite_eq_left w]
  unfold traceCost traceAt profile
  rw [u]
  rfl

theorem debit_bound (y : Chart k f) (t : Indices M J₀) (p : Chart d g) (e : Indices M L)
    (l : i < pow k) (v : Level d a)
    (h : ∀ j, j < pow d → priced k f G E n J₀ o d g r i
      (sampleStream k f G E n J₀ o d L s (L i r)) j c m z) :
    debit k f G E n J₀ o d L s a z m (install (f i) r) ≤
      weighted (weighted (pow d) c) (square z) := by
  let W := sampleStream k f G E n J₀ o d L s (L i r)
  have w : StreamD M W := fun z j => sample_array y G E n t o d e s (Num.const _) z j
  rw [wt_assoc]
  apply cover_tally (spentD (residualD k) o d a
    (strainD (domainD y n E) (residualD k) (pickedD y G t) o d a z
      (Bank.row (guideD y G E n t o d e s) z)))
    (A₀:=costTable k f G E n J₀ o d g r i W z) (costsD y G E n t o p r i w z)
    (fun j l => costs_cap y t w (h j l))
  intro j _ u
  apply tracked_cap y p l _ z v
  intro q
  apply u
  unfold spent off Digit
  rw [(chart_install y l r).2,ite_eq_left q.symm]

theorem debit_capped (y : Chart k f) (t : Indices M J₀) (p : Chart d g) (e : Indices M L)
    (l : n ≤ pow k) (u : i < n) (v : Level d a) (x : Switch.tracked k f G E n J₀ o d L s r) :
    ∃ c, Capped (debit k f G E n J₀ o d L s a) c (install (f i) r) := by
  have w : StreamD M (sampleStream k f G E n J₀ o d L s (L i r)) :=
    fun z j => sample_array y G E n t o d e s (Num.const _) z j
  obtain ⟨c,g⟩ := price_cap y t p w (x i u)
  refine ⟨weighted (pow d) c,fun m => ?_⟩
  obtain ⟨j,h⟩ := g m
  exact ⟨j,fun _ q => debit_bound y t p e (tll u l) v (h _ q)⟩

end Stopping
end IU222FO.Decode
