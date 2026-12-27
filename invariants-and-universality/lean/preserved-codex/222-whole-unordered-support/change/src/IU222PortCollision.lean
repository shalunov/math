import IU222SearchVotes
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {a b p q i j : N M}

theorem port_inj (u : port a = port b) : a = b := injS (injS u)

theorem return_smaller (e : lo p = port (partner a)) : gen a p < p := by
  have u := port_grows a (partner a) (hi p)
  rw [← e, IU223FO.Path.unpair_all] at u
  rw [gen,columnMove,ite_eq_left e]
  exact u

theorem cross_descent (d : a ≠ b) (u : lo p ≠ port (partner a))
    (e : gen a p = gen b i) : p < i := by
  have h : p < gen a p ∧ lo (gen a p) = port a :=
    column_growth a (partner a) p u
  rw [e] at h
  by_cases r : lo i = port (partner b)
  · exact trans h.1 (return_smaller r)
  have w : lo (gen b i) = port b := (column_growth b (partner b) i r).2
  exact (d (port_inj (h.2.symm.trans w))).elim

theorem impossible_cross (d : a ≠ b)
    (u : lo p ≠ port (partner a)) (v : lo q ≠ port (partner b))
    (r : i ≤ q) (s : j ≤ p)
    (e : gen a p = gen b i) (f : gen b q = gen a j) : False :=
  nlt (ll s (.inr (tll (cross_descent d u e) r))) (cross_descent (Ne.symm d) v f)

end IU222FO.Decode
