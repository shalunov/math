import IU222MaskedCocycle
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


open IU223FO.Path (unpair_all)
variable {a b i : N M}

def skipPort (a i : N M) := if i < a then i else S i
def restorePort (a i : N M) := if i < a then i else pred i

theorem skip_ne (a i : N M) : skipPort a i ≠ a := by
  unfold skipPort
  split
  · intro e; subst i; exact ir _ (by assumption)
  next h =>
    intro e; subst a; exact h (next _)

theorem restore_skip (a i : N M) : restorePort a (skipPort a i) = i := by
  by_cases l : i < a
  · rw [skipPort,ite_eq_left l,restorePort,ite_eq_left l]
  rw [skipPort,ite_eq_right l,restorePort,ite_eq_right (fun t => l (trans (next _) t)),pred_s]

theorem skip_restore (h : i ≠ a) : skipPort a (restorePort a i) = i := by
  rcases split_lt i a with l|l
  · rw [restorePort,ite_eq_left l,skipPort,ite_eq_left l]
  have t := l.resolve_left (Ne.symm h)
  rw [restorePort,ite_eq_right (nlt l)]
  rcases casesN i with e|⟨j,e⟩
  · rw [e] at t; exact (lt0 _ t).elim
  rw [e,pred_s,skipPort,ite_eq_right (nlt (ltS.mp (e ▸ t)))]

def port (a : N M) := S (S a)
def widen (a i : N M) := cp (skipPort (port a) (lo i)) (hi i)
def narrow (a i : N M) := cp (restorePort (port a) (lo i)) (hi i)

theorem widen_avoids (a i : N M) : lo (widen a i) ≠ port a := by
  rw [widen,lo_cp]; exact skip_ne _ _

theorem narrow_widen (a i : N M) : narrow a (widen a i) = i := by
  rw [narrow,widen,lo_cp,hi_cp,restore_skip,unpair_all]

theorem widen_narrow (h : lo i ≠ port a) : widen a (narrow a i) = i := by
  rw [widen,narrow,lo_cp,hi_cp,skip_restore h,unpair_all]

theorem port_grows (a b i : N M) : widen a i < cp (port b) i := by
  have l : plus (lo i) (hi i) ≤ i := by
    have h := ll (leT (plus (lo i) (hi i))) (leP _ (hi i))
    exact ll h (.inl (unpair_all i))
  have v : skipPort (port a) (lo i) ≤ S (lo i) := by
    unfold skipPort; split
    · exact .inr (next _)
    exact refl _
  apply cp_lt
  apply llt (monoL _ v)
  rw [sp,port,sp,sp]
  exact ltS.mpr (Sle.mpr (ltS.mpr (ll l (leQ _ _))))

def columnMove (a b i : N M) :=
  if lo i = port b then widen a (hi i) else cp (port a) (narrow b i)

theorem column_round (a b i : N M) : columnMove b a (columnMove a b i) = i := by
  by_cases h : lo i = port b
  · simp only [columnMove,ite_eq_left h,ite_eq_right (widen_avoids _ _),narrow_widen]
    rw [← h,unpair_all]
  simp only [columnMove,ite_eq_right h,lo_cp,ite_true,hi_cp,widen_narrow h]

theorem column_growth (a b i : N M) (h : lo i ≠ port b) :
    i < columnMove a b i ∧ lo (columnMove a b i) = port a := by
  have l := port_grows b a (narrow b i)
  rw [widen_narrow h] at l
  rw [columnMove,ite_eq_right h,lo_cp]
  exact ⟨l,rfl⟩

end IU222FO.Decode
