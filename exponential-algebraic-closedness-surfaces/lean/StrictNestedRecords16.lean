module
public import StrictNestedFrame16
public import StrictSaturatedDefect16
public import StrictOriginalBlockRecords16
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m r:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

variable {Z:Type} [AddCommGroup Z] [Module.IsTorsionFree ℤ Z] {W:Set (Point n)} {R:Point n→Prop} {X:Set (Vec n)}
def sortSet (S:Set (Fin n)):(Fin (Fintype.card S)⊕Fin (Fintype.card (↥(Sᶜ:Set (Fin n)))))≃Fin n:=
  ((Fintype.equivFin S).symm.sumCongr (Fintype.equivFin ↥(Sᶜ:Set (Fin n))).symm).trans (Equiv.Set.sumCompl S)
theorem left_sort (S:Set (Fin n)):range (leftPick (sortSet S))=S:=by
  ext j;constructor
  · rintro ⟨i,rfl⟩;exact ((Fintype.equivFin S).symm i).property
  · intro h;exact ⟨(Fintype.equivFin S) ⟨j,h⟩,congrArg Subtype.val ((Fintype.equivFin S).symm_apply_apply _)⟩
theorem restrict_labels (s:Fin m↪Fin n)(b:Fin r↪Fin n)(h:range b⊆range s):
    ∃d:Fin r↪Fin m,d.trans s=b:=by
  choose j hj using fun i:Fin r=>h (show b i∈range b from ⟨i,rfl⟩)
  let d:Fin r↪Fin m:=⟨j,fun i k eq=>b.injective ((hj i).symm.trans ((congrArg s eq).trans (hj k)))⟩
  exact ⟨d,DFunLike.ext _ _ hj⟩

theorem nested_records (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (B:Rows m n)(bs:Sat B)(fd:DefRows W X B)(mini:∀r, r < m → ∀D:Rows r n,¬DefRows W X D)
    (G:Row n→ₗ[ℤ]Z)(core:∀i,G (B i)=0)(outside:∃v,G v≠0):
    ∃(U H:Rows n n)(slow:Set (Fin n))(e:Fin m↪Fin n)(k:ℕ)(g:Fin k↪Fin n),
      U*H=1 ∧ H*U=1 ∧ slow.Nonempty ∧ slow≠Set.univ ∧ selectRows e*U=B ∧
      range e⊆slow ∧ range g=slowᶜ ∧ (∀v,G (v ᵥ* U)=0 ↔ Supported slow v) ∧
      CompleteRecord (pairMap U '' V) slow ∅ e ∧ CompleteRecord (pairMap U '' V) slowᶜ slow g:=by
  obtain ⟨U,H,S,b,rt,lt,be,span,test⟩:=nested_frame B bs G core
  have bp:=fd.1
  have hit:S.Nonempty:=⟨b ⟨0,bp⟩,span ⟨_,rfl⟩⟩
  have pr:S≠Set.univ:=by
    intro eq;obtain ⟨v,nz⟩:=outside;apply nz
    have h:Supported S (v ᵥ* H):=by intro i hi;exact (hi (eq ▸ mem_univ i)).elim
    simpa only [Matrix.vecMul_vecMul,lt,Matrix.vecMul_one] using (test _).mpr h
  let η:=sortSet S
  have ses:range (leftPick η)=S:=left_sort S
  obtain ⟨d,de⟩:=restrict_labels (leftPick η) b (ses.symm ▸ span)
  have left:selectRows (d.trans (leftPick η))*U=B:=de ▸ be
  haveI:Nonempty S:=nonempty_coe_sort.mpr hit
  have kp:0<Fintype.card S:=Fintype.card_pos
  obtain ⟨j,hj⟩:=Set.nonempty_compl.mpr pr
  haveI:Nonempty ↥(Sᶜ:Set (Fin n)):=⟨⟨j,hj⟩⟩
  have fq:0<Fintype.card ↥(Sᶜ:Set (Fin n)):=Fintype.card_pos
  have ds:=split_counts η
  have kn:Fintype.card S<n:=by omega
  obtain ⟨lo,hi⟩:=original_records hq sf st M U H rt lt η kp kn d (left ▸ fd) mini
  rw [de,ses] at lo;rw [ses] at hi
  exact ⟨U,H,S,b,_,rightPick η,rt,lt,hit,pr,be,span,(right_comp η).trans (congrArg (fun S : Set (Fin n)=>Sᶜ) ses),test,lo,hi⟩
end EAC.ResultI.Weighted15.Block16
end
