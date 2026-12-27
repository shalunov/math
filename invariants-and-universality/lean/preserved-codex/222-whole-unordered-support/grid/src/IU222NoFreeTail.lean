import IU222LikelihoodAccount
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

open Switch (prodN prod0 prodS prodD)
variable {t u₀ : N M}

theorem growth_of_free (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (v : 0 < d) (w : Chart d g) (b : FreeTail P X Y d g r) :
    ∃ t, grows P X Y d g t r := by
  obtain ⟨u,⟨q,h⟩,e,t,l⟩ := b
  refine ⟨t,fun a => ?_⟩
  obtain ⟨m,_,s⟩ := gross_growth p x y v (t:=t) l e (budget (pow d) q a)
  let j := plus m (four M)
  refine ⟨j,fun z g₀ => crossed_mono p x y w ?_ (leP m (four M))⟩
  have t₀ := llt (leP _ _) g₀
  have x₀ := llt (zle _) t₀
  have z₀ := ll (leQ _ _) (.inr g₀)
  apply byContradiction
  intro c
  have f := fitted p x y w x₀ (t:=t) l u c
  have k : capital P X Y d g a t z m r ≤ quota z a m :=
    (IU823FO.total _ _).resolve_right (fun v => c ⟨u,.inr v⟩)
  exact nlt (fit_bound f (pow_pos _) x₀ (h m z t₀ z₀) k) (s _ x₀)

theorem no_free_tail (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (v : 0 < d) (w : Chart d g) : AE M (fun r => ¬FreeTail P X Y d g r) := by
  apply (fair_game ad p x y w).imp
  intro r f e
  obtain ⟨t,l⟩ := growth_of_free p x y v w e
  exact f t l

theorem no_obstacle {p₀ : Fn M} (ad : AD M) (y : Chart k f) (v : n ≤ pow k)
    (u : 0 < d) (w : Chart d g) (t : Chart (twice d) p₀) (l : eight M < pow d)
    (h : Obstacle k f G E n d T₀ U₀ V₀ g p₀) : False := by
  have p : Region M (Domain k f n E) := domainD y n E
  have z : SignalD M (picked k f G (slots T₀ U₀ V₀)) := pickedD y G h.1.coded
  obtain ⟨r,c,a⟩ := free_witness ad y v w t l h (gameD p (residualD k) z w)
    (fair_game ad p (residualD k) z w)
  obtain ⟨j,e⟩ := growth_of_free p (residualD k) z u w a
  exact c j e

theorem resolution (M : Model.{u}) (ad : AD M) :
    FiniteSlices M ∧ Unordered M ∧ Singleton M := by
  rcases support_or_penalty M ad with a|⟨x,n,G,C,E,k,f,h,v⟩
  · exact a
  let b := plus (S n) (eight M)
  have u : 0 < S b := ltS.mpr (zle _)
  have z : pow (S n) < pow (S b) := llt (power_inc (leP _ _)) (scale_step _)
  have l : eight M < pow (S b) := IU823FO.trans (ltS.mpr (leQ _ _)) (pow_high _)
  obtain ⟨g,p,T,U,V,y,w,t⟩ := v _ u z l
  exact (no_obstacle ad h.chart h.size u y w l t).elim

end Stopping
end IU222FO.Decode
