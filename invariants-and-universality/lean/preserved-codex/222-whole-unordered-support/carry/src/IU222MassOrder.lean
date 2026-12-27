import IU222PredictorBit
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q R U : Real M → Prop} {a b c k : N M}

/-- Comparison of a times the mass of P and b times the mass of Q. -/
def MassLE (P Q : Real M → Prop) (a b : N M) := ¬ ratio P Q b a

theorem massLE_def :
    MassLE P Q a b ↔ ∀ k, weighted a (units P k) ≤ weighted b (S (units Q k)) := by
  unfold MassLE ratio
  rw [not_exists]
  exact forall_congr' fun k => ⟨fun t => (total _ _).resolve_right t,nlt⟩

theorem pow_high (n : N M) : n < pow n := by
  apply D.ind (r:=fun i => i < pow i) _ (pow_pos _) _ n
  · let i := Num.norm (V.root M)
    exact i.lt (stretchD (Num.const 1) i)
  intro i a
  have t := strictR (pow i) (pow_pos i)
  rw [p0] at t
  rw [pow,stretch_s]
  exact llt (Sle.mpr a) t

theorem massLE_of_error (p : Region M P) (q : Region M Q) (c : N M)
    (h : ∀ k, weighted a (units P k) ≤ plus (weighted b (units Q k)) c) :
    MassLE P Q a b := by
  rintro ⟨k,t⟩
  have l := wt_monoR a (units_refine p k c).1
  have u := wt_monoR b (Sle.mpr (units_refine q k c).2)
  rw [wt_stretch] at l u
  have y := ll (ll l (h _)) (monoL c (ll (wt_monoR b (.inr (next _))) u))
  have e := stretch_mono c (Sle.mpr t)
  have f (i : N M) : stretch (S i) c = plus (stretch i c) (pow c) := by
    rw [show S i = plus i 1 by rw [show (1:N M) = S 0 from rfl,ps,p0],stretch_add]; rfl
  rw [f] at e
  exact nlt (ll e y) (strictR _ (pow_high _))

theorem massLE_add (ad : AD M) (p : Region M P) (q : Region M Q)
    (r : Region M R) (u : Region M U)
    (l : MassLE P Q a b) (t : MassLE R U a b)
    (d : ∀ s, Q s → U s → False) :
    MassLE (fun s => P s ∨ R s) (fun s => Q s ∨ U s) a b := by
  have v : Region M (fun s => P s ∨ R s) := fun s => (p s).or (r s)
  have w : Region M (fun s => Q s ∨ U s) := fun s => (q s).or (u s)
  apply massLE_of_error v w (plus (plus b (plus b b)) a)
  intro k
  have h := units_upper p r v (fun _ => id) k
  rw [ps,sp] at h
  have z := (units_add ad q u w d (fun _ => Iff.rfl) k).2
  have e := sum_mono (massLE_def.mp l k) (massLE_def.mp t k)
  rw [weighted_s,weighted_s,add_swap,← wt_add,← wt_add] at e
  have g := wt_monoR a (ltS.mp h)
  rw [weighted_s] at g
  apply ll g
  apply ll (monoL a (ll e (monoL _ (wt_monoR b z))))
  simp only [weighted_s,add_assoc]; exact refl _

theorem units_sub_error (r : Region M R) (p : Region M P) (q : Region M Q)
    (a : Thin Q k) (v : ∀ s, R s → P s ∨ Q s) :
    units R k ≤ plus (units P k) (S 1) := by
  rw [show (1 : N M) = S 0 from rfl,ps,ps,p0]
  exact units_loss r p q v a

theorem massLE_approx (p : Region M P) (q : Region M Q)
    (v : ∀ k, ∃ P' Q' : Real M → Prop, MassLE P' Q' a b ∧
      units P k ≤ plus (units P' k) (S 1) ∧ units Q' k ≤ plus (units Q k) (S 1)) :
    MassLE P Q a b := by
  apply massLE_of_error p q (plus (plus (weighted b (S 1)) b) (weighted a (S 1)))
  intro k
  obtain ⟨P',Q',h,l,t⟩ := v k
  have e := ll (massLE_def.mp h k) (wt_monoR b (monoS t))
  rw [weighted_s,wt_add] at e
  have g := wt_monoR a l
  rw [wt_add] at g
  apply ll (ll g (monoL _ e))
  rw [add_assoc,add_assoc,add_assoc]
  exact refl _

end IU222FO.Decode
