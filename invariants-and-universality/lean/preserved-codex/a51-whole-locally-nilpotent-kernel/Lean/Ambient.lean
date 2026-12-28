module

public import Factor

/-!
An arbitrary ambient test on a controlled chart domain. The number
of cuts is chosen before both tests, and before the controlled domain.
The test for the internal barrier is fixed independently of the pasting
length and of every later radius.
-/
@[expose] public section
noncomputable section
namespace Weiss.Lift
open Classical Set
open scoped Pointwise

variable {G X Q : Type*} [Group G] [Group Q] [MulAction G X]
  [MeasurableSpace X] [StandardBorelSpace X] [Countable G]
  {K : Subgroup G} [K.Normal] {Y A : Set X} {c : Chart K Y Q}
  {S T V : Set G} {e n q C i j : ℕ}

omit [Countable G] [StandardBorelSpace X] in
theorem larger {W : Fin q → Set X} (h : Building S T i A W) (p : i ≤ j) :
    Building S T j A W :=
  ⟨h.measurable,fun a => (h.cut a).weaken p,fun a => (h.protect a).weaken p,h.rest.weaken p⟩

omit [StandardBorelSpace X] in
theorem paste (ha : BorelAction G X) (hs : Test S) (ht : Test T)
    (ma : MeasurableSet A) (f : X → Fin n) (C : ℕ)
    (run : ∀ i < n, ∃ m : ℕ, enlarged (localS S (level C i)) T (level C i) m ≤ level C (i+1) ∧
      ∃ W : Fin q → Set X, Barrier (localS S (level C i)) (localT (localS S (level C i)) T)
        m {x | x ∈ A ∧ (f x).val = i} W) :
    ∃ Z : Set X, Good T q Z ∧ ∃ m, Small S (A ∩ Z) m := by
  have step (i) (l : i ≤ n) :
      ∃ W : Fin q → Set X, Building S T (level C i) {x | x ∈ A ∧ (f x).val < i} W := by
    induction i with
    | zero =>
      rw [show {x | x ∈ A ∧ (f x).val < 0} = ∅ by ext; simp,levelStart]
      exact ⟨_,larger (Building.start _ _) (by decide)⟩
    | succ i ih =>
      obtain ⟨_,h⟩ := ih (by omega)
      obtain ⟨_,le,_,u⟩ := run i l
      have eq : {x | x ∈ A ∧ (f x).val < i+1} =
          {x | x ∈ A ∧ (f x).val < i} ∪ {x | x ∈ A ∧ (f x).val = i} := by
        ext x
        simp only [mem_ofPred_eq,mem_union]
        rw [← and_or_left]
        exact and_congr_right fun _ => by omega
      rw [eq]
      exact ⟨_,larger (h.next ha hs ht u) le⟩
  obtain ⟨W,h⟩ := step _ le_rfl
  rw [show {x | x ∈ A ∧ (f x).val < n} = A by ext x; exact and_iff_left (f x).isLt] at h
  have u := h.finish ma
  refine ⟨_,Good.of_cuts (W := fun j => W j ∩ A) (fun j => ⟨u.measurable j,u.cut j⟩),_,
    u.rest.sub Subset.rfl ?_⟩
  exact fun _ h => remaining_iff.mpr ⟨h.1,(remaining_iff.mp h.2).2⟩

theorem ambient (ha : BorelAction G X) (nil : LocallyNilpotent K) (c : Chart K Y Q) :
    Ordered.Barrier c := by
  intro F hf fk
  obtain ⟨q,inner⟩ := Box.quantified ha nil hf.fin fk
  refine ⟨q,?_⟩
  intro S hs sf A ma a T ht
  have sk : S ⊆ (K : Set G) :=
    sf.trans (show (Subgroup.closure F : Set G) ⊆ _ from (Subgroup.closure_le _).mpr fk)
  let U := T*T
  have hu := ht.fin.mul ht.fin
  obtain ⟨R,hr,rk,known⟩ := a.correct hu
  let E := closeTest (S ∪ twists U⁻¹ S)
  have he : Test E := toTest (hs.fin.union (twistsFinite hu.inv hs.fin))
  have ek : E ⊆ (K : Set G) := close_sub (union_subset sk (twistsSub _ sk))
  let V := closeTest (R ∪ twists U E)
  have hv : Test V := toTest (hr.fin.union (twistsFinite hu he.fin))
  have vk : V ⊆ (K : Set G) := close_sub (union_subset rk (twistsSub _ ek))
  obtain ⟨e,est⟩ := inner S hs.fin sf V hv.fin vk
  obtain ⟨C,pos,grow⟩ := growth nil hs sk T e
  obtain ⟨n,f,mf,b⟩ := ready ha nil he ek hu C
  apply paste ha hs ht ma f C
  intro i hi
  have up := (grow i).1.trans (levelMono pos hi)
  let D := level C i
  have wide : D+2 ≤ radius D := by unfold radius; omega
  obtain ⟨W,w⟩ := est _ (by omega : 2 ≤ radius D) (hs.localS D)
    (hv.pow _) (pow_subset_pow_right hs.one wide) Subset.rfl
  refine ⟨_,(grow i).2,_,w.transfer (subset_univ _)
    (ma.inter ((mf.map Fin.val) i)) ?_⟩
  intro x hx y hy h
  exact correct a known ht (subset_union_left.trans subset_close)
    (subset_union_right.trans subset_close) (subset_union_left.trans subset_close)
    (subset_union_right.trans subset_close) b up hx.1 (Fin.ext (hx.2.trans hy.2.symm)) h he

end Weiss.Lift
