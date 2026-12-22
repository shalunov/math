module
public import ECCountCanonicalVisible16
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix MvPolynomial
open scoped Classical
namespace EAC.ResultI.Phase15
open Return14 StrictCone StrictCone.Freeze15
variable {n h k l:ℕ} {V:Set (Point n)} {H:Rows h n} {S:Rows k n}

theorem PhysicalChow.main_records (D:PhysicalChow V H S)
    (τ:Vec (l+1)→CoordRing (actualBase V H)→ₐ[ℂ]ℂ) (v:Vec (l+1))
    {J:Type} (A Q:J→CoordRing (actualBase V H)) (g:CoordRing (actualBase V H))
    (o:D.guard.requests⊕J→ℤ) (u:D.guard.requests⊕J→Vec (l+1)→ℂ)
    (cert:CoefficientsOn τ (Sum.elim D.guard.value A) (Sum.elim (fun _=>1) Q) g v o u):
    CoefficientsOn τ D.C.A D.C.Q g v (fun i=>o (.inl (.inl i))) (fun i=>u (.inl (.inl i))):=by
  refine ⟨?_,fun i hi=>?_⟩
  · filter_upwards [cert.1] with w hw wn
    refine ⟨(hw wn).1,fun i=>?_⟩
    have hh:τ w 1≠0 ∧ (τ w (D.C.A i)/τ w 1≠0 ↔ D.C.A i≠0):=(hw wn).2 (.inl (.inl i))
    simpa only [D.ones] using hh
  have hh:OrderUnit (fun z=>τ z (D.C.A i)/τ z 1) v (o (.inl (.inl i))) (u (.inl (.inl i))):=cert.2 (.inl (.inl i)) hi
  simpa only [D.ones] using hh

theorem PhysicalChow.has_coeff (D:PhysicalChow V H S)
    (ω:CoordRing (actualBase V H)→ₐ[ℂ]ℂ)(ok:ω D.h≠0):∃i,D.C.A i≠0:=by
  by_contra! all
  obtain ⟨T,bad⟩:=(D.active _ ok).1.2.2.2.2.1
  simp [all,HEval] at bad

theorem PhysicalChow.valid_mul (D:PhysicalChow V H S)
    (c:CoordRing (actualBase V H))(ω:CoordRing (actualBase V H)→ₐ[ℂ]ℂ)(ok:ω (c*D.h)≠0):
    D.C.valid (residualTotal V H S) ω:=(D.active _ (right_ne_zero_of_mul ((map_mul ω ..) ▸ ok))).1

theorem reach_dimensions {d e j h n:ℕ}(he:e=j)(hd:h+2+d≤n)(hn:e+h+2=n):
    n-h=j+2 ∧ d≤j:=by omega
end EAC.ResultI.Phase15
end
