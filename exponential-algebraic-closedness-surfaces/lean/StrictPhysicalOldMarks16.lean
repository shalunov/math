module
public import StrictOldPhysicalSlots16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Algebra Polynomial Real
open scoped Classical
namespace EACJensen16.OldGrowth
open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15 EAC.ResultI.Weighted15.Leaf16
variable {n k:ℕ}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
abbrev Presentation (n k:ℕ):= Polynomial (MvPolynomial (Slots n k) ℂ)
def ambientRead (A:Rows k n)(P:Presentation n k)(t:ℂ)(x:Vec n):ℂ:=
  P.eval₂ (MvPolynomial.eval (signals (EAC.graph x)∘labels A)) t
theorem old_mark_rep (A:Rows k n)(p:Polynomial (OldRing q A)):
    ∃P:Presentation n k,∀(η:OldRing q A→ₐ[ℂ]ℂ)(x:Vec n)(t:ℂ),
      (∀i,η (oldSlot q A i)=signals (EAC.graph x) (labels A i))→
      p.eval₂ η.toRingHom t=ambientRead A P t x:=by
  have su:Function.Surjective (MvPolynomial.aeval (R:=ℂ) (oldSlot q A)):=by
    rw [←AlgHom.range_eq_top,←Algebra.adjoin_range_eq_range_aeval,oldSlot_generates]
  obtain ⟨P,rfl⟩:=Polynomial.map_surjective ((MvPolynomial.aeval (R:=ℂ) (oldSlot q A)).toRingHom) su p
  refine ⟨P,fun η x t eq=>?_⟩
  rw [eval₂_map,ambientRead];congr 1
  apply RingHom.ext;intro a;change η ((MvPolynomial.aeval (oldSlot q A)) a)=_
  rw [MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval]
  exact congrArg (fun f=>MvPolynomial.eval f a) (funext eq)
theorem ambient_moderate (w:WeightedContact V)(v:Vec 2)(vo:v∈w.O)(A:Rows k n)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(P:Presentation n k):
    Moderate (physicalFilter v) (scale w.a) (fun p=>ambientRead A P p.1 (reading w p)):=by
  have basic:=clock_basics (⊤:Filter Unit) (fun _=>1) (Eventually.of_forall fun _=>le_rfl) v w.a
  have big:=basic.mono (fun _ h=>h.2.2)
  induction P using Polynomial.induction_on' with
  | add f g h j=>
    simpa only [ambientRead,eval₂_add] using plus _ _ big h j
  | monomial m c=>
    have st:=poly _ _ big (fun p=>signals (EAC.graph (reading w p))∘labels A) (actual_slot w v vo A ord) c
    have ph:Moderate (physicalFilter v) (scale w.a) (fun p=>p.1^m):=by
      refine ⟨0,le_rfl,basic.mono fun p h=>?_⟩
      simpa only [zero_mul,exp_zero,norm_pow] using pow_le_one₀ (norm_nonneg p.1) h.2.1 (n:=m)
    simpa only [ambientRead,eval₂_monomial] using times _ _ big st ph
theorem physical_marks (w:WeightedContact V)(v:Vec 2)(vo:v∈w.O)(A:Rows k n)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a){m:ℕ}(f:Fin m→Polynomial (OldRing q A)):
    ∃P:Fin m→Presentation n k,∃C≥0,
      (∀ᶠu in physicalFilter v,∀j,‖ambientRead A (P j) u.1 (reading w u)‖≤exp (C*scale w.a u)) ∧
      ∀(η:OldRing q A→ₐ[ℂ]ℂ)(x:Vec n)(t:ℂ),(∀i,η (oldSlot q A i)=signals (EAC.graph x) (labels A i))→
        ∀j,(f j).eval₂ η.toRingHom t=ambientRead A (P j) t x:=by
  classical
  choose P read using fun j=>old_mark_rep A (f j)
  choose C cp up using fun j=>ambient_moderate w v vo A ord (P j)
  refine ⟨P,∑j,C j,Finset.sum_nonneg (fun j _=>cp j),?_,fun η x t h j=>read j η x t h⟩
  filter_upwards [(Filter.eventually_all).mpr up] with p h j
  exact (h j).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f:=C) (fun j _=>cp j) (Finset.mem_univ j)) (by dsimp [scale];positivity)))
end EACJensen16.OldGrowth
end
