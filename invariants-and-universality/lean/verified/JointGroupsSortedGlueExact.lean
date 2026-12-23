module
public import JointGroupsSortedFreeExact
public import JointGroupsSequenceMultilinearExact

@[expose] public section
open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

section CommonNames
variable {P : SortedOperationSignature.{u}} {a : Cardinal.{u}} (A : SortedAddCode P a)
local instance sameSigRawSourceGroup (s : P.sorts) : AddCommGroup (A.carrier s).verts := (A.carrier s).agroup
variable {L : Type u} [AddCommGroup L]
variable (S : ∀ s, AdditiveStages (A.carrier s).verts)
variable (Q : ∀ s, StageCyclicPresentation (A.carrier s).verts (S s) a)
variable (e : ∀ s n, (S s).level n →+ L)

def commonName (s : P.sorts) : (A.carrier s).verts →ₗ[ℤ] SequenceQuotient L :=
  ((S s).seqEmbedding (e s)).toIntLinearMap

def stageCommonReceiver
    (R : SequenceQuotient (SequenceQuotient L) →+ SequenceQuotient L)
    (B : (f : P.Sym) → ℕ → MultilinearMap ℤ (fun _ : Fin (P.arity f) => L) (SequenceQuotient L))
    (f : P.Sym) : MultilinearMap ℤ (fun _ : Fin (P.arity f) => SequenceQuotient L) (SequenceQuotient L) :=
  R.toIntLinearMap.compMultilinearMap (sequenceMultilinear (B f))

theorem sorted_receiver_stage {f : P.Sym} {n : ℕ}
    (B : MultilinearMap ℤ (fun _ : Fin (P.arity f) => L) (SequenceQuotient L))
    (h : ∀ j : (i : Fin (P.arity f)) → (Q (P.input f i)).I n,
      B (fun i => e (P.input f i) n ((Q (P.input f i)).gen n (j i))) =
        commonName A S e (P.output f) (A.operate f (fun i => ((Q (P.input f i)).gen n (j i)).val)))
    (x : ∀ i, (S (P.input f i)).level n) :
    B (fun i => e (P.input f i) n (x i)) =
      commonName A S e (P.output f) (A.operate f (fun i => (x i).val)) := by
  let ord (i : Fin (P.arity f)) := (Q (P.input f i)).ord n
  let u (i : Fin (P.arity f)) :=
    ((e (P.input f i) n).comp ((Q (P.input f i)).iso n).toAddMonoidHom).toIntLinearMap
  let v (i : Fin (P.arity f)) :=
    (((S (P.input f i)).level n).subtype.comp ((Q (P.input f i)).iso n).toAddMonoidHom).toIntLinearMap
  have he : B.compLinearMap u =
      (commonName A S e (P.output f)).compMultilinearMap ((A.operate f).compLinearMap v) := by
    apply finite_multicyclic_ext (P.arity f) (fun i => (Q (P.input f i)).I n) ord
    exact h
  have hm := DFunLike.congr_fun he (fun i => ((Q (P.input f i)).iso n).symm (x i))
  change B (fun i => e (P.input f i) n (((Q (P.input f i)).iso n) (((Q (P.input f i)).iso n).symm (x i)))) =
    commonName A S e (P.output f) (A.operate f
      (fun i => (((Q (P.input f i)).iso n) (((Q (P.input f i)).iso n).symm (x i))).val)) at hm
  simpa only [AddEquiv.apply_symm_apply] using hm

theorem sorted_receiver_glues
    (B : (f : P.Sym) → ℕ → MultilinearMap ℤ (fun _ : Fin (P.arity f) => L) (SequenceQuotient L))
    (h : ∀ (f : P.Sym) (n : ℕ) (j : (i : Fin (P.arity f)) → (Q (P.input f i)).I n),
      B f n (fun i => e (P.input f i) n ((Q (P.input f i)).gen n (j i))) =
        commonName A S e (P.output f) (A.operate f (fun i => ((Q (P.input f i)).gen n (j i)).val)))
    (sR : ∀ s n, ∃ p : L →+ (S s).level n, Function.LeftInverse p (e s n)) :
    (∀ s, PureAddEmbedding (commonName A S e s).toAddMonoidHom) ∧
    ∃ R : SequenceQuotient (SequenceQuotient L) →+ SequenceQuotient L,
      ∀ f x,
        stageCommonReceiver (P:=P) R B f (fun i => commonName A S e (P.input f i) (x i)) =
          commonName A S e (P.output f) (A.operate f x) := by
  obtain ⟨R,hR⟩ := sequenceQuotient_diagonal_retract L
  choose p hp using sR
  refine ⟨fun s => (S s).seqEmbedding_pure (e s) (p s) (hp s),R,fun f x => ?_⟩
  let c := commonName A S e (P.output f) (A.operate f x)
  let z (i : Fin (P.arity f)) := (S (P.input f i)).threadValue (e (P.input f i)) (x i)
  change R (sequenceMultilinear (B f) (fun i => sequenceMk (z i))) = c
  rw [sequenceMultilinear_on]
  suffices hk : sequenceMk (fun k => B f k (fun i => z i k)) =
      sequenceDiagonal (SequenceQuotient L) c by rw [hk,hR]
  apply (sequenceMk_eq_iff _ _).mpr
  obtain ⟨N,hN⟩ := stage_tuple_eventual (fun i => S (P.input f i)) x
  refine ⟨N,fun k hk => ?_⟩
  let x' (i : Fin (P.arity f)) : (S (P.input f i)).level k := ⟨x i,hN k hk i⟩
  have he : (fun i => z i k) = fun i => e (P.input f i) k (x' i) := funext fun i =>
    (S (P.input f i)).threadValue_in (e (P.input f i)) (x i) k (hN k hk i)
  change B f k (fun i => z i k) = c
  rw [he]
  exact sorted_receiver_stage A S Q e (B f k) (h f k) x'
end CommonNames

#print axioms sorted_receiver_glues
end
end IU.Root.Ch17.JointGroups
