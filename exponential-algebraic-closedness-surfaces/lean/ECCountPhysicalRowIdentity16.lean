module
public import ECCountAmbientSupport16
@[expose] public section
noncomputable section
open Set Matrix Algebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type}[Field K][Algebra ℂ K]{n k m:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem physical_rows (hc:ClosedG V)(hq:Generic V q)(U H:Rows n n)(rt:U*H=1)(lt:H*U=1)
    (s:Fin k↪Fin n)(g:Fin m↪Fin n)(A:Rows k n)(eqA:selectRows s*U=A)
    (S B:Set (Fin n))(es:range s=S)(eg:range g=B)(dis:Disjoint B S)
    (F:LaurentRing (slowField q A) m)(hz:relativeEval hq hc A (selectRows g*U) F=0)
    (L:PhysicalGenerator hq hc A (selectRows g*U) F)(P:BlockEquation (pairMap U '' V) B S)
    (eq:∀p:Point n,Torus p.2→blockRead P (pairMap U p)=physicalCut A (selectRows g*U) L.eqn p):
    range P.row=extendRow g '' (↑L.eqn.coeff.support:Set (Row m)):=by
  subst A;subst B;subst S
  obtain ⟨Z,ez⟩:=generator_display hc hq U H rt lt s (selectRows g) (range g) (extend_inj g) (extend_supported g) F hz L
  have eq':∀p:Point n,Torus p.2→blockRead P p=blockRead Z.data p:=by
    intro p tp
    have same:= (eq (pairMap H p) (mon_torus H tp)).trans (ez (pairMap H p) (mon_torus H tp)).symm
    rwa [uncouple H U rt p tp] at same
  rw [support_of_read_eq P Z.data dis (adapted_closed hc U H rt lt).1 eq',L.support_eq]
  ext r;constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(Z.labels i).val,(Z.labels i).property,(Z.support_eq i).symm⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨i,eqi⟩:=Z.labels.surjective ⟨v,hv⟩
    exact ⟨i,(Z.support_eq i).trans (congrArg (fun z:↥F.coeff.support=>extendRow g z.val) eqi)⟩
theorem original_slow_rows (hc:ClosedG V)(hq:Generic V q)(w:WeightedContact V)(s:Fin k↪Fin n)(es:range s=w.slow)
    (F:LaurentRing (slowField q (noneRows n)) k)(hz:relativeEval hq hc (noneRows n) (selectRows s*w.U) F=0)
    (L:PhysicalGenerator hq hc (noneRows n) (selectRows s*w.U) F)
    (eq:∀p:Point n,Torus p.2→blockRead w.P (pairMap w.U p)=physicalCut (noneRows n) (selectRows s*w.U) L.eqn p):
    range w.P.row=extendRow s '' (↑L.eqn.coeff.support:Set (Row k)):=
   physical_rows hc hq w.U w.H w.right w.left (emptySlot n) s _ (Subsingleton.elim _ _) ∅ w.slow (empty_slot n) es (by simp) F hz L w.P eq
theorem original_fast_rows (hc:ClosedG V)(hq:Generic V q)(w:WeightedContact V)(η:(Fin k⊕Fin m)≃Fin n)(es:range (leftPick η)=w.slow)
    (G:LaurentRing (slowField q (selectRows (leftPick η)*w.U)) m)(hz:relativeEval hq hc _ (selectRows (rightPick η)*w.U) G=0)
    (L:PhysicalGenerator hq hc _ (selectRows (rightPick η)*w.U) G)
    (eq:∀p:Point n,Torus p.2→blockRead w.Q (pairMap w.U p)=physicalCut _ (selectRows (rightPick η)*w.U) L.eqn p):
    range w.Q.row=extendRow (rightPick η) '' (↑L.eqn.coeff.support:Set (Row m)):=
   physical_rows hc hq w.U w.H w.right w.left (leftPick η) (rightPick η) _ rfl w.slow w.slowᶜ es (by rw [right_comp,es]) disjoint_compl_left G hz L w.Q eq
end EAC.ResultI.Weighted15.Block16
end
