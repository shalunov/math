module
public import WeightedSourceContact16
public import WeightedWallSpan15
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Cardinal MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14
variable {n m:ℕ} {F:Type} [Field F] [CharZero F] [Algebra ℂ F]
variable {I J:Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def Edge {k:ℕ}(p:I→Fin k→ℚ):Type:={s:I×I//NewtonWall p s.1 s.2}
def edgeDiff {k:ℕ}(p:I→Fin k→ℚ)(i:Edge p):Fin k→ℚ:=p i.val.1-p i.val.2
def bank {k:ℕ}(p:I→Fin k→ℚ)(z:Fin k→F)(s:Edge p):F:=residueLinear z (edgeDiff p s)
def fullSupport {k:ℕ}(p:I→Fin k→ℚ):Prop:=Submodule.span ℚ {v|∃a b,v=p b-p a}=⊤
theorem reverse_edge {k:ℕ}(p:I→Fin k→ℚ){a b:I}(e:NewtonWall p a b):NewtonWall p b a:=by
  obtain ⟨ne,w,t,hi,dir⟩:=e
  refine ⟨ne.symm,w,t.symm,fun j=>(hi j).trans_eq t.symm,?_⟩
  intro j eq;obtain ⟨s,sv⟩:=dir j (eq.trans t)
  refine ⟨1-s,?_⟩;rw [sub_smul,one_smul,←neg_sub (p b) (p a),smul_neg,←sv];abel
theorem edge_range {k:ℕ}(p:I→Fin k→ℚ):range (edgeDiff p)=wallDirections p:=by
  ext v;constructor
  · rintro ⟨s,rfl⟩;exact ⟨s.val.2,s.val.1,reverse_edge p s.property,rfl⟩
  · rintro ⟨a,b,e,rfl⟩;exact ⟨⟨⟨b,a⟩,reverse_edge p e⟩,rfl⟩
theorem coordinates_in_bank (p:I→Fin n→ℚ)(z:Fin n→F)(full:fullSupport p)(i:Fin n):
    z i∈Algebra.adjoin ℂ (range (bank p z)):=by
  let a:Fin n→ℚ:=Pi.single i 1
  have all:Submodule.span ℚ (range (edgeDiff p))=⊤:=(congrArg (Submodule.span ℚ) (edge_range p)).trans ((newton_wall_span p).trans full)
  have haveA:a∈Submodule.span ℚ (range (edgeDiff p)):=all ▸ trivial
  have h:=residue_span (K:=ℂ) (edgeDiff p) z a haveA
  have id:residueLinear z a=z i:=by
    rw [residueLinear_apply,Finset.sum_eq_single i]
    · simp [a]
    · intro j _ ne;simp [a,Pi.single_eq_of_ne ne]
    · simp
  rwa [id] at h
theorem independent_exposed_rows (p:I→Fin n→ℚ)(q:J→Fin m→ℚ)(x:Fin n→F)(y:Fin m→F)
    (ps:fullSupport p)(qs:fullSupport q)(move:∃j,Transcendental ℂ (x j))(move':∃j,Transcendental ℂ (y j))
    (rank:(2:Cardinal)≤trdeg ℂ (adjoin ℂ (range x∪range y))):
    ∃s:Edge p,∃u:Edge q,AlgebraicIndependent ℂ (![bank p x s,bank q y u]:Fin 2→F):=by
  let X:=bank p x;let Y:=bank q y
  have left (i):x i∈Algebra.adjoin ℂ (range X):=coordinates_in_bank p x ps i
  have right (j):y j∈Algebra.adjoin ℂ (range Y):=coordinates_in_bank q y qs j
  have sub:adjoin ℂ (range x∪range y)≤adjoin ℂ (range X∪range Y):=by
    apply Algebra.adjoin_le; rintro z (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact Algebra.adjoin_mono Set.subset_union_left (left i)
    · exact Algebra.adjoin_mono Set.subset_union_right (right j)
  let T:=adjoin ℂ (range x∪range y)
  obtain ⟨B,base⟩:=exists_isTranscendenceBasis ℂ T
  have sz:#(Fin 2)≤#B:=by rw [mk_fin,base.cardinalMk_eq_trdeg];exact rank
  obtain ⟨e⟩:=Cardinal.le_def _ _ |>.mp sz
  let b:Fin 2→F:=fun j=>(e j).val.val
  have indep:AlgebraicIndependent ℂ b:=(base.1.comp e e.injective).map' (f:=T.val) Subtype.val_injective
  have tuple:(![b 0,b 1]:Fin 2→F)=b:=by funext j;fin_cases j <;> rfl
  have fromT (j):IsAlgebraic (adjoin ℂ (range X∪range Y)) (b j):=isAlgebraic_algebraMap (A:=F) (⟨b j,sub (e j).val.property⟩:adjoin ℂ (range X∪range Y))
  obtain ⟨i,xi⟩:=move;obtain ⟨j,yj⟩:=move'
  apply independent_wall_pair X Y (block_moves X (x i) xi (isAlgebraic_algebraMap (A:=F) (⟨_,left i⟩:adjoin ℂ (range X))))
    (block_moves Y (y j) yj (isAlgebraic_algebraMap (A:=F) (⟨_,right j⟩:adjoin ℂ (range Y)))) (b 0) (b 1) (tuple ▸ indep) (fromT 0) (fromT 1)
end EAC.ResultI.Weighted15.Fan
end
