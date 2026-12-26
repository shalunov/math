import PosPart

open Set

namespace FD

variable {X : ℕ → Type}

def pre (n : ℕ) (x : Part X univ) : Part X (Iio n) := rest (subset_univ _) x

variable [∀ i, TopologicalSpace (X i)]

def boxes (O : Set (Part X univ)) (n : ℕ) : Set (Part X (Iio n)) :=
  interior {r | ∀ x, pre n x = r → x ∈ O}

/-- Every neighbourhood contains a cylinder from a sufficiently long prefix. -/
theorem exists_boxes {O : Set (Part X univ)} (ho : IsOpen O) {x : Part X univ}
    (hx : x ∈ O) (n : ℕ) : ∃ m > n, pre m x ∈ boxes O m := by
  obtain ⟨I, U, hu, hU⟩ := isOpen_pi_iff.mp ho x hx
  let m := max n (I.sup Subtype.val) + 1
  have hi (i : I) : i.val.val < m :=
    Nat.lt_succ_of_le (le_max_of_le_right (Finset.le_sup (f := Subtype.val) i.property))
  let B (i : I) := (fun r : Part X (Iio m) => r ⟨i.val.val, hi i⟩) ⁻¹' U i.val
  refine ⟨m, Nat.lt_succ_of_le (le_max_left _ _), mem_interior.mpr ⟨⋂ i, B i, ?_, ?_, ?_⟩⟩
  · intro r hr y hy
    subst r
    exact hU fun i h => mem_iInter.mp hr ⟨i,h⟩
  · exact isOpen_iInter_of_finite fun i =>
      (hu i.val i.property).1.preimage (continuous_apply (⟨i.val.val, hi i⟩ : Iio m))
  · exact mem_iInter.mpr fun i => (hu i.val i.property).2

/-- Glue a sequence of actual extending prefixes. Each step commits an
entire cylinder to the open requirement at the previous length. -/
theorem chain (O : ℕ → Set (Part X univ)) (hd : Antitone O)
    (P : ∀ n, Part X (Iio n) → Prop) (h : ℕ) (init : ∃ r, P h r)
    (step : ∀ n, h ≤ n → ∀ r, P n r → ∃ m, ∃ hnm : n < m, ∃ s : Part X (Iio m),
      rest (Iio_subset_Iio hnm.le) s = r ∧ P m s ∧ s ∈ boxes (O n) m) :
    ∃ x : Part X univ, (∀ n, x ∈ O n) ∧ ∀ n, ∃ m ≥ n, P m (pre m x) := by
  let A := Σ n : ℕ, {r : Part X (Iio n) // h ≤ n ∧ P n r}
  let R (a b : A) := ∃ hab : a.1 < b.1, rest (Iio_subset_Iio hab.le) b.2.1 = a.2.1 ∧
    b.2.1 ∈ boxes (O a.1) b.1
  have serial (a : A) : ∃ b, R a b := by
    obtain ⟨m, hm, s, hs, hp, ho⟩ := step a.1 a.2.2.1 a.2.1 a.2.2.2
    exact ⟨⟨m, s, a.2.2.1.trans hm.le, hp⟩, hm, hs, ho⟩
  choose f hf using serial
  obtain ⟨r, hr⟩ := init
  let a : ℕ → A := Nat.rec (motive := fun _ => A) ⟨h,r,le_rfl,hr⟩ (fun _ => f)
  have hs (k : ℕ) : R (a k) (a (k+1)) := hf (a k)
  have hm : StrictMono fun k => (a k).1 := strictMono_nat_of_lt_succ fun k => (hs k).choose
  have hl (k : ℕ) : k ≤ (a k).1 := hm.id_le k
  have hc {j k : ℕ} (hjk : j ≤ k) :
      rest (Iio_subset_Iio (hm.monotone hjk)) (a k).2.1 = (a j).2.1 := by
    induction hjk with
    | refl => rfl
    | @step k le ih =>
      exact (congrArg (rest (Iio_subset_Iio (hm.monotone le))) (hs k).choose_spec.1).trans ih
  let x : Part X univ := fun i => (a (i.val+1)).2.1 ⟨i.val, hl (i.val+1)⟩
  have he (k : ℕ) : pre (a k).1 x = (a k).2.1 := by
    funext i
    rcases le_total (i.val+1) k with h₁ | h₂
    · exact (congrFun (hc h₁) ⟨i.val, hl (i.val+1)⟩).symm
    · exact congrFun (hc h₂) i
  refine ⟨x, fun n => hd (hl n) ?_, fun n => ⟨(a n).1, hl n, ?_⟩⟩
  · exact interior_subset (hs n).choose_spec.2 x (he (n+1))
  · rw [he]
    exact (a n).2.2.2

#print axioms exists_boxes
#print axioms chain

end FD
