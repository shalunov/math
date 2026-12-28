import IU13BTraceQuotient
import RiseTrack

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000

open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Reading
open IU13B2.Dyadic.InternalTree.Rise IU13B2.Dyadic.InternalTree.Construction
open IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge.Projective.Short
variable {π τ Z Q : M.obj} {φ ψ : Formula}

open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Rank
open IU13B2.Dyadic.FirstTrace IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {J L₀ R₀ P₀ : M.obj}

/-- A genuine generic on the exact cut extends to a full generic.
All ground dense sets are met. Prefix compatibility alone is never
used as a genericity criterion. -/
theorem enlarge_filter [Countable M.obj] (it : Iteration M S L₀ T D) (i : M.mem a M.omegaTwo)
    (c : Cut M S a Q) (u : Generic (internalOrder (cut_order it.orderOn c)) G) :
    ∃ H, Generic (internalOrder it.orderOn) H ∧ segment M H Q = G := by
  classical
  obtain ⟨x,h⟩ := u.nonempty
  obtain ⟨x₀,x₁⟩ := (c _).mp (u.valid _ h)
  have : Nonempty M.obj := ⟨x⟩
  obtain ⟨e,b⟩ := exists_surjective_nat M.obj
  let V := {p // Viable M S a G p}
  let O := internalOrder it.orderOn
  have next (n : ℕ) (v : V) : ∃ w : V, Refines O w.val v.val ∧
      (DenseOn M S L₀ (e n) → M.mem w.val (e n)) := by
    by_cases d : DenseOn M S L₀ (e n)
    · obtain ⟨t,k,r,j⟩ := quotient_dense it i c u v.property d
      exact ⟨⟨t,k⟩,⟨k.1,v.property.1,r⟩,fun _ => j⟩
    exact ⟨v,self v.property.1,fun l => (d l).elim⟩
  let start : V := ⟨x,x₀,x,h,earlier_prefix it x₀ x₁⟩
  let row : ℕ → V := Nat.rec start (fun n v => (next n v).choose)
  have chain (n m : ℕ) (t : n ≤ m) : Refines O (row m).val (row n).val := by
    induction m,t using Nat.le_induction with
    | base => exact self (row _).property.1
    | succ m _ ih => exact (next m (row m)).choose_spec.1.trans ih
  let H : Set M.obj := {p | ∃ n, Refines O (row n).val p}
  have hit (n) : (row n).val ∈ H := ⟨n,self (row n).property.1⟩
  have m : Meets M S L₀ H := by
    refine ⟨fun _ ⟨_,l⟩ => l.2.1,⟨_,hit 0⟩,?_,?_,?_⟩
    · rintro p q ⟨n,hp⟩ l d
      exact ⟨n,hp.trans ⟨hp.2.1,l,d⟩⟩
    · rintro p q ⟨n,hp⟩ ⟨k,hq⟩
      exact ⟨_,hit (max n k),((chain _ _ (le_max_left _ _)).trans hp).2.2,
        ((chain _ _ (le_max_right _ _)).trans hq).2.2⟩
    intro B d
    obtain ⟨n,rfl⟩ := b B
    exact ⟨_,(next n (row n)).choose_spec.2 d,hit (n+1)⟩
  have g := (meeting_iff it.orderOn).mpr m
  have d := segment_generic it i c g
  refine ⟨H,g,maximal_filter (cut_order it.orderOn c) ((meeting_iff _).mp d)
    ((meeting_iff _).mp u) ?_⟩
  rintro p ⟨⟨n,l⟩,k⟩
  obtain ⟨v,q,t,w⟩ := (row n).property
  obtain ⟨p₀,p₁⟩ := (c _).mp k
  exact u.weaker _ t _ ⟨u.valid _ t,k,(it.projections.restrict _ i _ _ v w).2.2.1 _ p₀ p₁ l.2.2⟩

end IU13B1.TraceName
