import IU222ScreenCut
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {x W r : Real M} {l h n k : N M} {c : M.obj}

/-- Single finite-cylinder numerical alternative. Both events are
decided by the same length n. The second event is contained in the
threshold preimage for the fixed family. -/
def FinitePressure (k l : N M) :=
  ∃ (n : N M) (P Q : Real M → Prop), Region M P ∧ Region M Q ∧ Local n P ∧ Local n Q ∧
    (∀ r, Q r → Crowded l P r) ∧ stretch (size P n) k ≤ pow n ∧
    pow n < stretch (size Q n) (S k)

theorem finite_pressure (v : Pressure x W k l) : FinitePressure k l := by
  obtain ⟨h,n,⟨U,d,u⟩,b⟩ := v
  have w : ¬ Thin (fun r => ∃ n, FullShadow U k l n r) (S k) := by
    intro g
    exact b (g.sub (fun _ a => shadow_cover (crowd_up (exitRegion _ _ _ _ _ _)
      (P:=ExitTree x W (S k) l (S h) n) (Q:=OpenAt U k) (fun t => openR _ _ t) u a)))
  obtain ⟨m,e⟩ := not_forall.mp (fun t => w (increasing_thin (shadowD U k l)
    (shadow_local U k l) (shadow_mono U k l) (S k) t))
  exact ⟨m,stage U k m,FullShadow U k l m,stageR _ _ _,
    fun r => shadowD U k l (Num.const _) r,stageL _ _ _,shadow_local _ _ _ _,
    fun r t => t r (fun _ _ => rfl), (bound_iff U k).mp d m,(split_lt _ _).resolve_right e⟩

theorem durable_positive {P : Real M → Prop} (ad : AD M)
    (p : Region M P) (z : AE M P)
    (u : Bound W (S (S (three M)))) (v : ¬Pressure x W (three M) l) :
    ¬Vanishes (fun r => P r ∧ Survives x W (three M) l 0 r) := by
  intro bad
  have j : three M = S (S 1) := by
    unfold three twice
    rw [show (1:N M) = S 0 from rfl,ps,p0,ps,ps,p0]
  have g := survive_budget ad x u v 0 (by rw [j]; exact ltS.mpr (zle _))
  have e : pred (three M) = S 1 := by rw [j,pred_s]
  rw [e] at g
  have t := ((raw_law ad p).mp z (S (S 1))).either (bad (S (S 1)))
  apply whole_not_thin M
  apply (g.either t).sub
  intro r _
  by_cases h : Survives x W (three M) l 0 r
  · exact .inr (or_iff_not_imp_left.mpr (fun e => ⟨not_not.mp e,h⟩))
  exact .inl h

end IU222FO.Decode
