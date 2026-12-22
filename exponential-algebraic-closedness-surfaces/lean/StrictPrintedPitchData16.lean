module
public import WeightedPerturbedFibre16
public import StrictPrintedMark16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Topology Algebra MvPolynomial Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread StrictCone StrictCone.Freeze15 EACJensen16.Raw16
variable {K:Type}[Field K][Algebra ℂ K]{n k m l v:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}
def pitchSlots (H:Rows l n)(y:Vec n):Vec (l+l):=Fin.append (addMap H y) (expo (addMap H y))
theorem pitch_exact (H:Rows l n)(x y:Vec n)(i:Fin l):
    pitchSlots H y (Fin.natAdd l i)*Complex.exp (EACJensen16.Raw16.shift H (Fin.castAdd l) (pitchSlots H y) x i)=Complex.exp (lin (H i) x):=by
  simp only [pitchSlots,Fin.append_right,Fin.append_left,EACJensen16.Raw16.shift,addMap,expo,lin,←Complex.exp_add];congr 1;ring
abbrev Form (l v n:ℕ):=MvPolynomial (Vars (l+l) v n l) ℂ
def rawVar (i:Fin n):Form l v n:=X (.inr (.inr (.inl i)))
def expVar (i:Fin l):Form l v n:=X (.inr (.inr (.inr i)))
def atLabels (iA:Fin k→Fin l):Fin n⊕Fin k→Form l v n:=Sum.elim rawVar (fun j=>expVar (iA j))
def printCut (A:Rows k n)(C:Rows m n)(f:LaurentOver (baseRing q A) m)
    (iA:Fin k→Fin l)(iC:↥f.coeff.support→Fin l):Form l v n:=
  ∑a:↥f.coeff.support,aeval (atLabels iA) (slotPoly A (f.coeff a.val))*expVar (iC a)
theorem printCut_read (H:Rows l n)(A:Rows k n)(C:Rows m n)(f:LaurentOver (baseRing q A) m)
    (iA:Fin k→Fin l)(iC:↥f.coeff.support→Fin l)(aa:∀j,H (iA j)=A j)(cc:∀a,H (iC a)=rowProd a.val C)
    (F:Vec v→Vec n)(y:Vec n)(u:Vec v):
    value F H (Fin.castAdd l) (Fin.natAdd l) (pitchSlots H y) u (printCut A C f iA iC)=physicalCut A C f (EAC.graph (F u)):=by
  let q₀:=pitchSlots H y
  let e:=env q₀ u (F u) (fun i=>q₀ (Fin.natAdd l i)*Complex.exp (EACJensen16.Raw16.shift H (Fin.castAdd l) q₀ (F u) i))
  have sig(i:Fin l):eval e (expVar i)=Complex.exp (lin (H i) (F u)):=by unfold expVar;rw [eval_X];exact pitch_exact H _ _ i
  have eq:(fun i=>eval e (atLabels iA i))=EAC.joint A (EAC.graph (F u)):=by
    funext i;rcases i with i|j
    · change eval e (X _)=(F u) i;rw [eval_X];rfl
    · change eval e (expVar (iA j))=chi (A j) (expo (F u));rw [sig,aa,chi_expo]
  unfold value printCut physicalCut
  change eval e _=_
  rw [map_sum]
  conv_rhs => rw [←Finset.sum_coe_sort]
  apply Finset.sum_congr rfl;intro a _
  rw [map_mul,sig,cc,←chi_expo]
  congr 1
  · change eval e (eval₂ MvPolynomial.C (atLabels iA) _)=_
    rw [←eval_assoc];exact congrArg (fun v=>eval v (slotPoly A (f.coeff a.val))) eq
  · exact congrFun (mon_comp (fun _:Fin 1=>a.val) C (expo_torus (F u))) 0
end EAC.ResultI.Weighted15.Block16
end
