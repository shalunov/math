module
public import StrictBlockSplit16
public import StrictBlockNewtonRows16
public import WeightedLiteralBlocks16
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m r:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

variable {k v:ℕ} {W:Set (Point n)} {R:Point n→Prop} {X:Set (Vec n)}

def CompleteRecord (Y:Set (Point n))(store earlier:Set (Fin n))(e:Fin m↪Fin n):Prop:=
  ∃P:BlockEquation Y store earlier, Nonempty (Fin P.m) ∧
    (∀i,Supported (range e) (P.row i)) ∧ Fan.fullSupport (Fan.supportRows e P.row)

theorem export_record (U:Rows n n)(s:Fin k↪Fin n)(e:Fin m↪Fin n)(store earlier:Set (Fin n))
    (eq:range s=earlier)(F:LaurentRing (slowField q (selectRows s*U)) m)(nz:F≠0)
    (f:FullQ (supportDirections F))(Z:DisplayUnder V q U s (selectRows e) store F):
    CompleteRecord (pairMap U '' V) store earlier e:=by
  subst earlier
  obtain ⟨a,ha⟩:=support_ne nz
  refine ⟨Z.data,⟨Z.labels.symm ⟨a,ha⟩⟩,fun i=>?_,?_⟩
  · rw [Z.support_eq];exact extend_supported e _
  · have eqr:Fan.supportRows e Z.data.row=fun i=>rationalRow (Z.labels i).val:=by
      funext i j;change ((Z.data.row i (e j):ℤ):ℚ)=_
      rw [Z.support_eq];exact congrArg (fun t:ℤ=>(t:ℚ)) (extend_read e (Z.labels i).val j)
    rw [eqr];exact rational_full F Z.labels f

theorem slow_in_basis (hc:ClosedG V)(hq:Generic V q)(U H:Rows n n)(rt:U*H=1)(lt:H*U=1)
    (e:Fin r↪Fin n)(slow:Set (Fin n))(incl:range e⊆slow)
    (A:Rows 0 n)(empty:selectRows (emptySlot n)*U=A)
    (F:LaurentRing (slowField q A) r)(pf:Prime F)(span:FullQ (supportDirections F))
    (fz:relativeEval hq hc A (selectRows e*U) F=0):
    CompleteRecord (pairMap U '' V) slow ∅ e:=by
  subst A
  obtain ⟨D⟩:=actual_display hc hq U H rt lt (emptySlot n) (selectRows e) slow (extend_inj e)
    (fun t j hj=>extend_supported e t j (mt (@incl j) hj)) F fz
  exact export_record U (emptySlot n) e slow ∅ (empty_slot n) F pf.ne_zero span D


theorem original_records (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (U H:Rows n n)(rt:U*H=1)(lt:H*U=1)(η:(Fin k ⊕ Fin m)≃Fin n)
    (kp:0<k)(kn:k<n)(b:Fin r↪Fin k)
    (fd:DefRows W X (selectRows (b.trans (leftPick η))*U))
    (minim:∀ i, i < r → ∀ C : Rows i n,¬DefRows W X C):
    CompleteRecord (pairMap U '' V) (range (leftPick η)) ∅ (b.trans (leftPick η)) ∧
    CompleteRecord (pairMap U '' V) (range (leftPick η))ᶜ (range (leftPick η)) (rightPick η):=by
  let s:=leftPick η;let g:=rightPick η;let e:=b.trans s
  let A:=selectRows s*U;let D:=selectRows b;let B:=selectRows e*U
  have db:D*A=B:=by change _*(_*_)=_*_;rw [←Matrix.mul_assoc,select_comp]
  obtain ⟨F,pf,ker,sp⟩:=original_minimal_equation hq sf M B fd minim
  have fz:= (ker F).mpr (dvd_refl F)
  have incl:range e⊆range s:=by rintro _ ⟨j,rfl⟩;exact ⟨b j,rfl⟩
  have first:=slow_in_basis sf.1.1 hq U H rt lt e (range s) incl (noneRows n) (Subsingleton.elim _ _) F pf sp fz
  refine ⟨first,?_⟩
  have ai:Indep A:=row_inherit s U H rt
  have di:Function.Injective D.vecMul:=extend_inj b
  have eq:relativeEval hq sf.1.1 (noneRows n) (D*A) F=0:=db ▸ fz
  obtain ⟨lo,hi⟩:=enlarged_rank hq sf M A ai kp kn D di F pf.ne_zero eq
  let C:=selectRows g*U
  let E:=H*(selectRows s)ᵀ;let G:=H*(selectRows g)ᵀ
  have split:E*A+G*C=1:=in_split U H lt η
  obtain ⟨Q,pq,gen⟩:=generic_relative_equation hq sf.1.1 sf.2.1 A E C G split (split_counts η) lo hi
  have z:relativeEval hq sf.1.1 A C Q=0:=(gen Q).mpr (dvd_refl Q)
  have span:=strict_fast_span hq sf A st E C G (split_counts η) split lo hi Q pq.irreducible z
  have sg:range g=(range s)ᶜ:=right_comp η
  obtain ⟨Z⟩:=actual_display sf.1.1 hq U H rt lt s (selectRows g) (range s)ᶜ (extend_inj g)
    (fun t=>sg ▸ extend_supported g t) Q z
  exact export_record U s g _ _ rfl Q pq.ne_zero span Z
end EAC.ResultI.Weighted15.Block16
end
