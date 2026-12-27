import IU222PathWeights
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

variable {d : N M}
def Overshoot (P : Real M → Prop) (X Y : Real M → Real M) (r s : Real M) :=
  ∀ d, 0 < d → ∀ j a, ∃ u, j < u ∧ ∀ W : Fn M, Inside W →
    Costs P X Y r s d j u W → weighted (pow a) (W j) < W u

theorem overshoot (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (h : Path P X Y r s) : Overshoot P X Y r s := by
  intro d v j a
  obtain ⟨u,g⟩ := block_growth p x y v h.1 (plus (baseAt 0 d j) a)
  have t : j < u := (split_lt _ _).resolve_right (fun e =>
    nlt (power_inc (ll (base_mono _ _ e) (leP _ _))) (part_unit p x y g))
  refine ⟨u,t,fun W z w => (split_lt _ _).resolve_right fun l => ?_⟩
  have c := (w j (refl _) t).1
  apply extend p x y h z w (.inr t)
  apply above_down g (wt_positive (pow_pos _) c)
  apply ll (wt_monoL _ (wt_monoR _ l))
  rw [← wt_assoc,pow_product,wt_swap,wt_assoc]
  exact refl _

theorem recurrent_advantage (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (h : Path P X Y r s) (v : 0 < d) (j : N M) :
    ∃ i, j ≤ i ∧ Part P X Y r s (baseAt 0 d i) d 1 (pow d) := by
  obtain ⟨u,t,g⟩ := overshoot p x y h d v j 0
  apply byContradiction
  intro e
  have q := g (fun _ => 1) (graph_exists (Num.const _)) (fun i l _ => by
    rw [wt_one]; exact ⟨next 0,fun f => e ⟨i,l,f⟩⟩)
  rw [wt_one,pow,stretch_zero] at q
  exact nlt (refl _) q

end Likelihood
end IU222FO.Decode
