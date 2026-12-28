import IU13BSparseFilter

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

theorem prior (o : Ordered M C E) (m : M.Map f M.omega C)
    (step : ∀ n, M.mem n M.omega → M.atPair E (M.app f (M.succ n)) (M.app f n))
    (j₀ : M.mem j M.omega) (i₀ : M.mem i j) :
    M.atPair E (M.app f j) (M.app f i) := by
  have h : ∀ j, M.mem j M.omega → ∀ i p q, M.mem i j → M.atPair f i p →
      M.atPair f j q → M.atPair E q p := by
    refine M.induct (push f (M.env E))
      (fun s => ∀ i p q, M.mem i (s 0) → M.atPair (s 1) i p → M.atPair (s 1) (s 0) q →
        M.atPair (s 2) q p) (by int16410) (fun _ _ _ a => (M.laws.empty_spec _ a).elim) ?_
    intro n k ih i p q t a b
    have v := step _ k
    rw [←map_at m b]
    rcases (M.mem_succ _ _).mp t with u|u
    · exact o.2.2 _ _ _ v (ih _ _ _ u a (m.2 _ k).2)
    subst i
    rw [←map_at m a]
    exact v
  exact h _ j₀ _ _ _ i₀ (m.2 _ (M.omega_ord.1 _ j₀ _ i₀)).2 (m.2 _ j₀).2

theorem chain (o : Ordered M C E) (m : M.Map f M.omega C)
    (step : ∀ n, M.mem n M.omega → M.atPair E (M.app f (M.succ n)) (M.app f n)) :
    ∃ F, (∀ p, M.mem p F ↔ ∃ i, M.mem i M.omega ∧ M.atPair E (M.app f i) p) ∧
      (∀ p, M.mem p F → M.mem p C) ∧
      (∀ p, M.mem p F → ∀ q, M.atPair E p q → M.mem q F) ∧
      ∀ p, M.mem p F → ∀ q, M.mem q F → ∃ r, M.mem r F ∧ M.atPair E r p ∧ M.atPair E r q := by
  obtain ⟨F,v⟩ := M.cut C (push M.omega (push f (M.env E)))
    (fun s => ∃ i x, M.mem i (s 1) ∧ M.atPair (s 2) i x ∧ M.atPair (s 3) x (s 0)) (by int16410)
  have eq (p) : M.mem p F ↔ ∃ i, M.mem i M.omega ∧ M.atPair E (M.app f i) p := by
    rw [v]
    constructor
    · rintro ⟨_,i,x,h,t,u⟩
      exact ⟨i,h,by rw [map_at m t]; exact u⟩
    rintro ⟨i,h,u⟩
    exact ⟨(o.2.1 _ _ u).2,_,_,h,(m.2 _ h).2,u⟩
  have on (i) (h : M.mem i M.omega) : M.mem (M.app f i) F :=
    (eq _).mpr ⟨i,h,o.1 _ (m.2 _ h).1⟩
  refine ⟨F,eq,fun _ b => ((v _).mp b).1,?_,?_⟩
  · intro p a q b
    obtain ⟨i,k,l⟩ := (eq _).mp a
    exact (eq _).mpr ⟨i,k,o.2.2 _ _ _ l b⟩
  intro p a q b
  obtain ⟨i,k,l⟩ := (eq _).mp a
  obtain ⟨j,n,r⟩ := (eq _).mp b
  rcases M.omega_ord.2.2 _ _ k n with rfl|u|u
  · exact ⟨_,on _ k,l,r⟩
  · exact ⟨_,on _ n,o.2.2 _ _ _ (prior o m step n u) l,r⟩
  exact ⟨_,on _ k,l,o.2.2 _ _ _ (prior o m step k u) r⟩

end IU13B1.Sparse
