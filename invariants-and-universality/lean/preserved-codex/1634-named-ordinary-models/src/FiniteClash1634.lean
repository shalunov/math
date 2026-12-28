import PrepMeet1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

/- Uniform finite version of the finite-support chain condition.
A fixed condition gives finitely many possible conflicting literals.
In each class the common literal can be removed. -/
variable {ι : Type*} {α : Type*}

theorem finite_cover_bound {S : Set α} {T : α → Set ι} {k : ℕ}
    (h : S.Finite) (u : ∀ x ∈ S, (T x).ncard ≤ k) :
    (⋃ x ∈ S, T x).ncard ≤ S.ncard * k := by
  induction S, h using Set.Finite.induction_on with
  | empty => simp
  | @insert a s e f ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem e f,Nat.add_mul,one_mul,add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (u a (Set.mem_insert _ _))
      (ih (fun _ h => u _ (Set.mem_insert_of_mem _ h))))

def flipLit (z : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ x y, z = pair x y then
    pair h.choose (if h.choose_spec.choose = ∅ then one else ∅) else z

theorem flip_pair {x d e : ZFSet.{u}} (hd : d ∈ digits) (he : e ∈ digits) (n : d ≠ e) :
    flipLit (pair x d) = pair x e := by
  classical
  unfold flipLit
  have h : ∃ a b, pair x d = pair a b := ⟨_,_,rfl⟩
  rw [dite_eq_left h]
  obtain ⟨m,l⟩ := pair_inj.mp h.choose_spec.choose_spec
  rw [← l,← m]
  rcases mem_pair.mp hd with rfl|rfl <;> rcases mem_pair.mp he with rfl|rfl
  · exact (n rfl).elim
  · simp
  · simp [Ne.symm zero_ne_one]
  exact (n rfl).elim

def clashBound : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * clashBound n + 1

def NoTwin (s : Set ZFSet.{u}) :=
  ∀ x d e, pair x d ∈ s → pair x e ∈ s → d = e

def Clash (s t : Set ZFSet.{u}) :=
  ∃ x d e, d ∈ digits ∧ e ∈ digits ∧ pair x d ∈ s ∧ pair x e ∈ t ∧ d ≠ e

theorem clash_bound (n : ℕ) (S : Set ι) (F : ι → Set ZFSet.{u}) (h : S.Finite)
    (a : ∀ i ∈ S, (F i).Finite ∧ (F i).ncard ≤ n ∧ NoTwin (F i))
    (b : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Clash (F i) (F j)) : S.ncard ≤ clashBound n := by
  induction n generalizing S F with
  | zero =>
    apply (Set.ncard_le_one h).mpr
    intro i hi j hj
    by_contra ne
    obtain ⟨x,d,_,_,_,e,_⟩ := b i hi j hj ne
    exact (Nat.not_lt_of_ge (a _ hi).2.1) ((Set.ncard_pos (a _ hi).1).mpr ⟨_,e⟩)
  | succ n ih =>
    by_cases k : S.Nonempty
    · obtain ⟨i,hi⟩ := k
      let T := fun z => {j ∈ S | flipLit z ∈ F j}
      have sub : S ⊆ (⋃ z ∈ F i, T z) ∪ {i} := by
        intro j hj
        by_cases eq : i = j
        · exact .inr eq.symm
        obtain ⟨x,d,e,hd,he,u,v,w⟩ := b i hi j hj eq
        exact .inl (Set.mem_biUnion u ⟨hj,(flip_pair hd he w).symm ▸ v⟩)
      have size (z) (_ : z ∈ F i) : (T z).ncard ≤ clashBound n := by
        let t := flipLit z
        refine ih (T z) (fun j => F j \ {t}) (h.subset (fun _ k => k.1)) ?_ ?_
        · intro j hj
          obtain ⟨q,l,f⟩ := a j hj.1
          refine ⟨q.sdiff,?_,fun x d e p u => f x d e p.1 u.1⟩
          rw [Set.ncard_sdiff_singleton_of_mem (show t ∈ F j from hj.2)]
          omega
        intro j hj k hk ne
        obtain ⟨x,d,e,hd,he,p,v,w⟩ := b j hj.1 k hk.1 ne
        exact ⟨x,d,e,hd,he,⟨p,fun eq => w ((a _ hk.1).2.2 x d e
          ((show pair x d = t from eq).symm ▸ (show t ∈ F k from hk.2)) v)⟩,
          ⟨v,fun eq => w ((a _ hj.1).2.2 x d e p
          ((show pair x e = t from eq).symm ▸ (show t ∈ F j from hj.2)))⟩,w⟩
      have g := (a i hi).1.biUnion (t := T) (fun _ _ => h.subset (fun _ s => s.1))
      apply (Set.ncard_le_ncard sub (g.union (Set.finite_singleton i))).trans
      apply (Set.ncard_union_le _ _).trans
      rw [Set.ncard_singleton,clashBound]
      exact Nat.add_le_add_right ((finite_cover_bound (a i hi).1 size).trans
        (Nat.mul_le_mul_right _ (a i hi).2.1)) _
    simp [Set.not_nonempty_iff_eq_empty.mp k]

end IU1634.Internal
