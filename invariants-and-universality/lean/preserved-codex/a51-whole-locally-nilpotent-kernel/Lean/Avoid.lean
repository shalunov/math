module

public import BorelProof.Clusters

/-!
Finite avoidance by counting.  No probability space on a Borel orbit is used.
The degree bound below may include the event itself.
-/
@[expose] public section
noncomputable section
namespace Weiss.Ordered

open Classical Set

variable {V E C Ω : Type*}

theorem countUnion {I : Type*} {s : Set I} (hs : s.Finite) {f : I → Set Ω}
    (hf : ∀ i ∈ s, (f i).Finite) {a b : ℕ} (h : ∀ i ∈ s, a * (f i).ncard ≤ b) :
    a * (⋃ i ∈ s, f i).ncard ≤ s.ncard * b := by
  induction s,hs using Set.Finite.induction_on with
  | empty => simp
  | @insert i s hi hs ih =>
    rw [biUnion_insert,ncard_insert_of_notMem hi hs,add_mul,one_mul,add_comm _ b]
    refine (Nat.mul_le_mul_left a (ncard_union_le _ _)).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add (h i (mem_insert _ _))
      (ih (fun _ w => hf _ (.inr w)) (fun _ w => h _ (.inr w)))

def safe (bad : E → Set Ω) (S : Set E) : Set Ω :=
  {x | ∀ e ∈ S, x ∉ bad e}

variable [Finite E] [Finite Ω] {D : ℕ} {bad : E → Set Ω} {near : E → Set E}

theorem conditional (hd : 0 < D) (deg : ∀ e, (near e).ncard ≤ D)
    (rate : ∀ e (J : Set E), (∀ i ∈ J, i ∉ near e) →
      4*D * (safe bad J ∩ bad e).ncard ≤ (safe bad J).ncard)
    (S : Set E) (e : E) :
    2*D * (safe bad S ∩ bad e).ncard ≤ (safe bad S).ncard := by
  induction bound : S.ncard using Nat.strong_induction_on generalizing S e with
  | h n ih =>
    let A := S ∩ near e
    let J := S \ near e
    have p := rate e J (fun _ h => h.2)
    have sub : safe bad S ⊆ safe bad J := fun _ h i hi => h i hi.1
    have b := (Nat.mul_le_mul_left (4*D)
      (ncard_mono (inter_subset_inter sub (Subset.refl (bad e))))).trans p
    suffices (safe bad J).ncard ≤ 2 * (safe bad S).ncard by
      rw [show 4*D = 2*(2*D) by omega, Nat.mul_assoc] at b
      omega
    by_cases ne : A.Nonempty
    · obtain ⟨v,hv,ev⟩ := ne
      have proper : J ⊂ S := ⟨sdiff_subset, fun h => (h hv).2 ev⟩
      have lt : J.ncard < n := by rw [← bound]; exact ncard_lt_ncard proper
      let W := ⋃ i ∈ A, safe bad J ∩ bad i
      have c : 2*D * W.ncard ≤ D * (safe bad J).ncard :=
        (countUnion (toFinite A) (fun i _ => toFinite (safe bad J ∩ bad i))
          (fun i _ => ih J.ncard lt J i rfl)).trans
          (Nat.mul_le_mul_right _ ((ncard_mono inter_subset_right).trans (deg e)))
      have t : safe bad J ⊆ safe bad S ∪ W := by
        intro x hx
        by_cases m : x ∈ safe bad S
        · exact .inl m
        unfold safe at m
        simp only [mem_ofPred_eq, not_forall, not_not] at m
        obtain ⟨i,hi,badx⟩ := m
        exact .inr (mem_iUnion₂.mpr
          ⟨i,⟨hi,by_contra fun u => hx i ⟨hi,u⟩ badx⟩,hx,badx⟩)
      rw [Nat.mul_comm 2 D, Nat.mul_assoc] at c
      have := Nat.le_of_mul_le_mul_left c hd
      have := (ncard_mono t).trans (ncard_union_le _ _)
      omega
    have eq : S = J := Subset.antisymm
      (fun _ h => ⟨h,fun u => ne ⟨_,h,u⟩⟩) sdiff_subset
    rw [← eq]
    omega

theorem avoidAll [Nonempty Ω] (hd : 0 < D) (deg : ∀ e, (near e).ncard ≤ D)
    (rate : ∀ e (J : Set E), (∀ i ∈ J, i ∉ near e) →
      4*D * (safe bad J ∩ bad e).ncard ≤ (safe bad J).ncard) :
    ∃ x, ∀ e, x ∉ bad e := by
  have ex (S : Set E) : (safe bad S).Nonempty := by
    induction S,toFinite S using Set.Finite.induction_on with
    | empty => exact ⟨Classical.arbitrary Ω, by simp [safe]⟩
    | @insert e S _ _ ih =>
      by_contra fail
      have h : safe bad S ⊆ safe bad S ∩ bad e := by
        intro x hx
        refine ⟨hx,by_contra fun m => fail ⟨x,?_⟩⟩
        rintro i (rfl|hi)
        · exact m
        exact hx _ hi
      have y := (Nat.mul_le_mul_left (2*D) (ncard_mono h)).trans
        (conditional hd deg rate S e)
      have := Nat.le_of_mul_le_mul_right (show 2*D * (safe bad S).ncard ≤
        1 * (safe bad S).ncard by simpa using y) ((ncard_pos (toFinite _)).mpr ih)
      omega
  obtain ⟨x,h⟩ := ex univ
  exact ⟨x,fun e => h e (mem_univ _)⟩

variable [Finite V] [Finite C] {I R : Type*} [Finite I] [Finite R]

/-- A successful resampling records only the old common value. -/
theorem resample (key : I → V) (inj : Function.Injective key)
    (S B : Set (V → C)) (tag : (V → C) → R)
    (keep : ∀ f ∈ B, ∀ g : I → C, Function.extend key g f ∈ S)
    (read : ∀ f ∈ B, ∀ g ∈ B, tag f = tag g → ∀ i, f (key i) = g (key i)) :
    B.ncard * Nat.card C ^ Nat.card I ≤ S.ncard * Nat.card R := by
  rw [← Nat.card_fun, ← ncard_univ (I → C), ← ncard_univ R, ← ncard_prod, ← ncard_prod]
  let code (p : (V → C) × (I → C)) := (Function.extend key p.2 p.1, tag p.1)
  refine ncard_le_ncard_of_injOn code (fun p h => ⟨keep _ h.1 _,mem_univ _⟩) ?_
  rintro ⟨f,a⟩ ⟨hf,_⟩ ⟨g,b⟩ ⟨hg,_⟩ eq
  obtain ⟨h,k⟩ := Prod.mk.inj eq
  refine Prod.ext (funext fun v => ?_) (funext fun i => ?_)
  · by_cases m : ∃ i, key i = v
    · obtain ⟨i,rfl⟩ := m
      exact read f hf g hg k i
    simpa only [Function.extend_apply' _ _ _ m] using congrFun h v
  simpa only [inj.extend_apply] using congrFun h (key i)

/-- Symmetric finite local lemma for forbidden agreement of shifted symbols.
A variable may be shared by many events and the events are labelled. -/
theorem avoidAgreement [Nonempty C] (key : E → I → V) (inj : ∀ e, Function.Injective (key e))
    (shift : E → I → C → C) (uniq : ∀ e i, Function.Injective (shift e i))
    (deg : ∀ v, {e | ∃ i, key e i = v}.ncard ≤ D)
    (pos : 0 < Nat.card I * D)
    (room : 4 * (Nat.card I * D) * Nat.card C ≤ Nat.card C ^ Nat.card I) :
    ∃ f : V → C, ∀ e, ¬ ∃ c, ∀ i, shift e i (f (key e i)) = c := by
  let hit (v : V) := {e | ∃ i, key e i = v}
  let N (e : E) := ⋃ i ∈ (univ : Set I), hit (key e i)
  let bad (e : E) := {f : V → C | ∃ c, ∀ i, shift e i (f (key e i)) = c}
  have bound (e : E) : (N e).ncard ≤ Nat.card I * D := by
    simpa only [one_mul,ncard_univ,N] using countUnion (finite_univ (α := I))
      (fun i _ => toFinite (hit (key e i))) (a := 1) (b := D)
      (fun i _ => (one_mul _).le.trans (deg _))
  apply avoidAll (bad := bad) pos bound
  intro e J hj
  let S := safe bad J
  let B := S ∩ bad e
  have ex (f : V → C) : ∃ c, f ∈ B → ∀ i, shift e i (f (key e i)) = c := by
    by_cases h : f ∈ B
    · obtain ⟨c,hc⟩ := h.2
      exact ⟨c,fun _ => hc⟩
    exact ⟨Classical.arbitrary C,fun w => (h w).elim⟩
  choose tag info using ex
  have r : B.ncard * Nat.card C ^ Nat.card I ≤ S.ncard * Nat.card C := by
    refine resample (key e) (inj e) S B tag ?_ ?_
    · intro f hf g i hi m
      obtain ⟨c,hc⟩ := m
      apply hf.1 i hi
      refine ⟨c,fun j => ?_⟩
      have dis : ¬∃ k, key e k = key i j := by
        rintro ⟨k,h⟩
        exact hj i hi (mem_iUnion₂.mpr ⟨k,mem_univ _,j,h.symm⟩)
      simpa only [Function.extend_apply' _ _ _ dis] using hc j
    intro f hf g hg eq i
    exact uniq e i ((info f hf i).trans (eq.trans (info g hg i).symm))
  have u : 0 < Nat.card C := Nat.card_pos
  apply Nat.le_of_mul_le_mul_right _ u
  rw [mul_comm _ (safe bad J ∩ bad e).ncard, Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ room).trans r

end Weiss.Ordered
end
end
