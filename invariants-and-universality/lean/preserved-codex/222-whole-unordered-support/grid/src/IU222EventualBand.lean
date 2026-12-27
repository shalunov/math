import IU222BandCharge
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

theorem band_count (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (w : Chart d g) (v : RiskBound P X Y o d g r) :
    ∃ b, ∀ m, tally (violation P X Y o d) m r ≤ b := by
  obtain ⟨q,h⟩ := v
  refine ⟨weighted q (sixteen M),fun m => ?_⟩
  let l := weighted (four M) (pow d)
  let z := plus (S m) (plus (four M) l)
  have a : m < z := tll (next m) (leP _ _)
  have b : four M ≤ z := ll (leP _ _) (leQ _ _)
  have c : l ≤ z := ll (leQ _ _) (leQ _ _)
  have e := llt (zle _) a
  have j : Indices M (booked P X Y o d g z) := fun i r => bookedD p x y o w (Num.const _) i r
  have k := tally_scale (a:=Decode.square z) (b:=sixteen M) (c:=0)
    (violationD p x y o d) j m r (fun i _ => by
      rw [p0]; exact violation_price p x y w o i r c e)
  rw [weighted_zero,p0] at k
  apply cancel_right (wt_positive e e)
  exact ll (ll k (wt_monoL _ (h _ _ a b))) (.inl (wt_swap _ _ _))

theorem band_tail (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (w : Chart d g) (v : RiskBound P X Y o d g r) :
    EventuallyBand P X Y (X r) (Y r) o d := by
  obtain ⟨b,l⟩ := band_count p x y w v
  apply byContradiction
  intro h
  let J := violation P X Y o d
  have u : Indices M J := violationD p x y o d
  suffices a : ∃ m, S b ≤ tally J m r from
    a.elim fun m a => nlt (l m) (Sle.mp a)
  refine D.ind (r:=fun i => ∃ m, i ≤ tally J m r) ?_ ⟨0,zle _⟩ ?_ (S b)
  · exact D.exN ((Num.norm (V.root M)).up.le
      (tallyD u (Num.norm (V.last _)) (RV.const _)))
  rintro i ⟨m,t⟩
  have a : ∃ j, m ≤ j ∧ ¬inBand P X Y o d j r :=
    byContradiction (fun c => h ⟨m,fun j y => byContradiction fun f => c ⟨j,y,f⟩⟩)
  obtain ⟨j,g,k⟩ := a
  have e : J j r = 1 := by unfold J violation; rw [ite_eq_right k]
  refine ⟨S j,?_⟩
  rw [tally_s u,e,show (1:N M) = S 0 from rfl,ps,p0]
  exact Sle.mpr (ltS.mpr (ll t (tally_mono u g _)))

theorem installed_norm (ad : AD M) (y : Chart k f) (G : M.obj) (E : Real M)
    (v : n ≤ pow k) (t : Indices M J₀) (o : N M) (w : Chart d g) :
    AE M (fun r => ∀ i, i < n →
      Normal (Domain k f n E) (residual k) (picked k f G J₀) o d g (install (f i) r)) := by
  have a : ChoiceDef M (fun i r =>
      Normal (Domain k f n E) (residual k) (picked k f G J₀) o d g (install (f i) r)) :=
    fun i r => normalD (domainD y n E) (residualD k) (pickedD y G t) o w
      (installD ((FnV.fixed y.1).call i) r)
  apply (uniform_iff ad y v a).mp
  apply (normalized_ae ad (domainD y n E) (residualD k) (pickedD y G t) o w).imp
  intro r j _
  rwa [chart_round y]

end Stopping
end IU222FO.Decode
