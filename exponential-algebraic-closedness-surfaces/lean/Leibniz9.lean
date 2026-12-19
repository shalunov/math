module
public import Uniform9
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo
variable {p r : ℕ}

abbrev Marks (p : ℕ) := Finset (Fin p × ℕ)
def marks (a : Index p) : Marks p :=
  Finset.univ.biUnion fun i => (Finset.range (a i)).image (Prod.mk i)
def counts (s : Marks p) : Index p := fun i => (s.filter (fun z => z.1 = i)).card

theorem mark_iff (a : Index p) (i : Fin p) (m : ℕ) :
    (i,m) ∈ marks a ↔ m < a i := by simp [marks]

theorem counts_marks (a : Index p) : counts (marks a) = a := by
  funext i
  have h : (marks a).filter (fun z => z.1 = i) = (Finset.range (a i)).image (Prod.mk i) := by
    ext ⟨j,m⟩
    by_cases e : j = i <;> simp [mark_iff,e,Ne.symm]
  rw [counts,h,Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),Finset.card_range]

theorem counts_le {s : Marks p} {a : Index p} (hs : s ⊆ marks a) (i : Fin p) :
    counts s i ≤ a i := by
  calc
    _ ≤ counts (marks a) i := Finset.card_le_card (Finset.filter_subset_filter _ hs)
    _ = _ := congrFun (counts_marks a) i

theorem count_add {s : Marks p} {i : Fin p} {m : ℕ} (h : (i,m) ∉ s) :
    counts (insert (i,m) s) = bump (counts s) i := by
  funext j
  simp only [counts,Finset.filter_insert,bump]
  by_cases e : i = j
  · subst j
    simp [Finset.card_insert_of_notMem (show (i,m) ∉ s.filter (fun z => z.1 = i)
      from fun hm => h (Finset.mem_filter.mp hm).1)]
  simp [e,Ne.symm e]

theorem bump_marks (a : Index p) (i : Fin p) :
    marks (bump a i) = insert (i,a i) (marks a) := by
  ext ⟨j,m⟩
  simp only [mark_iff,bump,Finset.mem_insert,Prod.mk.injEq]
  by_cases e : j = i
  · subst j; simp; omega
  simp [e]

abbrev Data (p : ℕ) := Index p → Space p → ℝ
def leibniz (D E : Data p) : Data p := fun a x =>
  ∑ s ∈ (marks a).powerset, D (counts s) x * E (counts (marks a \ s)) x

theorem leibniz_bump (D E : Data p) (a : Index p) (i : Fin p) (x : Space p) :
    leibniz D E (bump a i) x =
      ∑ s ∈ (marks a).powerset, (D (bump (counts s) i) x * E (counts (marks a \ s)) x +
        D (counts s) x * E (bump (counts (marks a \ s)) i) x) := by
  have hn : (i,a i) ∉ marks a := by simp [mark_iff]
  rw [leibniz,bump_marks,Finset.sum_powerset_insert hn,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have h : (i,a i) ∉ s := fun he => hn (Finset.mem_powerset.mp hs he)
  have h' : (i,a i) ∉ marks a \ s := fun he => hn (Finset.mem_sdiff.mp he).1
  have he : insert (i,a i) (marks a) \ insert (i,a i) s = marks a \ s := by
    ext y
    by_cases hy : y = (i,a i) <;> simp [hy,hn]
  rw [he,Finset.insert_sdiff_of_notMem _ h,count_add h',count_add h,add_comm]

theorem leibniz_coherent {D E : Data p} (hd : Coherent r D) (he : Coherent r E) :
    Coherent r (leibniz D E) := by
  intro a ha x y hx hy t ht
  have h (s) (hs : s ∈ (marks a).powerset) :=
    (hd (counts s) (fun i => lt_of_le_of_lt (counts_le (Finset.mem_powerset.mp hs) i) (ha i))
      x y hx hy t ht).mul
    (he (counts (marks a \ s)) (fun i => lt_of_le_of_lt (counts_le Finset.sdiff_subset i) (ha i))
      x y hx hy t ht)
  have h' := HasDerivAt.fun_sum h
  convert h' using 1 <;> try rfl
  simp only [leibniz_bump,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intros
  ring
end EAC.ResultI.Count.HP.Geo
end
