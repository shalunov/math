module
public import StrictGuardedSpecialization16
public import StrictOrdinaryPhysicalPatch16
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.Phase15
open Return14 StrictCone.Freeze15
variable {n k:ℕ} {V W:Set (Point n)} {R:Point n→Prop}
def mixedPoint (V:Set (Point n)) (H:Rows k n) (p:Point n) (hp:p∈V):CoordRing (actualBase V H)→ₐ[ℂ]ℂ:=
  atPoint _ _ (StrictInitial.subset_hull _ ⟨p,hp,rfl⟩)
theorem mixed_guard (hv:ClosedG V) (H:Rows k n) (a:CoordRing (actualBase V H)) (nz:a≠0):
    ∃Q:MvPolynomial (Coord n) ℂ,(∃p∈V,eval (coords p) Q≠0)∧
      ∀p,∀hp:p∈V,eval (coords p) Q≠0↔mixedPoint V H p hp a≠0:=by
  obtain ⟨P,rfl⟩:=Ideal.Quotient.mk_surjective a
  obtain ⟨f,g,hf,_,eq⟩:=regular_poly (slot_regular H) (poly_eval P)
  obtain ⟨Q,hQ⟩:=as_polynomial hf
  have same(p:Point n)(hp:p∈V):eval (coords p) Q≠0↔mixedPoint V H p hp (Ideal.Quotient.mk _ P)≠0:=by
    have e:=eq p (hv.1 p hp)
    have get:mixedPoint V H p hp (Ideal.Quotient.mk _ P)=eval (mixedSlot H p) P:=by simp [mixedPoint,atPoint,aeval_eq_eval]
    rw [get,←hQ,←e.2,mul_ne_zero_iff]
    exact and_iff_left e.1
  refine ⟨Q,?_,same⟩
  by_contra! empty
  apply nz
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro x hx
  apply hx (fun v=>eval v P) (poly_eval P)
  rintro _ ⟨p,hp,rfl⟩
  have z:=not_congr (same p hp)
  have bad:=z.mp (not_not.mpr (empty p hp))
  simpa [mixedPoint,atPoint,aeval_eq_eval] using not_ne_iff.mp bad

/-- Select the original complex additive fibre *after* assigning the
nonzero principal guard to each of countably many candidate integer frames,
but before the actual contact frame is known. -/
theorem prepare_mixed_guards {J:Type} [Countable J] (s:Surface V) (r:SelectorRanks V) (req:Request V R)
    (k:J→ℕ) (H:∀j,Rows (k j) n) (a:∀j,CoordRing (actualBase V (H j))) (nz:∀j,a j≠0):
    ∃W,FiberModel V R W∧∀j,
    ∃Q:MvPolynomial (Coord n) ℂ,(∃p∈W,eval (coords p) Q≠0)∧
      ∀p,∀hp:p∈V,eval (coords p) Q≠0↔mixedPoint V (H j) p hp (a j)≠0:=by
  classical
  choose Q pos eq using fun j=>mixed_guard s.1.1 (H j) (a j) (nz j)
  obtain ⟨W,model,keep⟩:=fiber_model_preserve s r req (range Q) (countable_range Q)
  exact ⟨W,model,fun j=>⟨Q j,keep _ (mem_range_self j) (pos j),eq j⟩⟩
end EAC.ResultI.Phase15
end

