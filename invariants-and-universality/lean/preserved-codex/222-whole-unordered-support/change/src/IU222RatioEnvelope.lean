import IU222LikelihoodPaths
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Likelihood
set_option maxHeartbeats 10000000
variable {G : M.obj} {T : N M → Real M → N M} {x r s E C : Real M}
    {n k m l b i j a : N M} {f : Fn M} {P Q : Real M → Prop} {X Y : Real M → Real M}

variable {d c e t : N M}

theorem part_unit (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (h : Prefix P X Y r s l a b) : a < b := by
  obtain ⟨u,v,w,h,z⟩ := h
  have g := ratio_unit (fun t => (cellDef p x y (Num.const _) (Num.const _) t).and
    (digitTests x (Num.const _) t)) (fun t => cellDef p x y (Num.const _) (Num.const _) t)
    (fun _ e => e.1) (z w (refl _))
  apply (split_lt _ _).resolve_right
  intro t
  exact nlt (ll (wt_monoR _ (.inr g)) (wt_monoL _ t)) h

theorem part_ceiling (h : Path P X Y r s)
    (l₁ : ¬Prefix P X Y r s l a b) (l₂ : ¬Part P X Y r s l d c e) :
    ¬Prefix P X Y r s (plus l d) (weighted a c) (weighted b e) := by
  have u := h.2 0 l d
  rw [start_part,start_part,zp] at u
  rintro ⟨v,w,m,t,q⟩
  obtain ⟨i,j⟩ := between_ratios t
  exact nlt ((u a b c e _ _).2 l₁ l₂ ⟨v,w,m,j,q⟩) i

theorem pow_product (a b : N M) : weighted (pow a) (pow b) = pow (plus a b) := by
  rw [wt_pow,pow,← stretch_assoc]; rfl

theorem part_step (h : Path P X Y r s) (l₁ : ¬Prefix P X Y r s l
    (weighted a c) (weighted (pow l) e))
    (l₂ : ¬Part P X Y r s l d t (weighted (pow d) c)) (v : 0 < c) :
    ¬Prefix P X Y r s (plus l d) (weighted a t) (weighted (pow (plus l d)) e) := by
  intro u
  have z := above_den u
  rw [← pow_product] at z
  apply part_ceiling h l₁ l₂
  apply above_down u
  · rw [← wt_assoc,wt_swap _ e,pow_product]
    rw [pow_product] at z
    exact wt_positive z v
  rw [wt_swap a c,← wt_assoc (weighted (pow l) e),wt_swap (pow l) e,pow_product,
    wt_swap (weighted a t) c,wt_assoc]
  exact refl _

end Likelihood
end IU222FO.Decode
