import IU923Category
import IU923Borel

/-! A single real lists the basic cylinders of an open scheme on `W`.
Flattening by `Nat.unpair` puts the bits in the same order as `cp`.
For `cp`, membership in a finite test then needs only finitely many bits,
so even the check of a whole listed cylinder uses only finite words. -/

open Set

namespace IU923.CategoryCode

def bits (x : W) (n : ℕ) : Bool := x n.unpair.1 n.unpair.2

def rows (b : ℕ → Bool) : W := fun i j => b (Nat.pair i j)

def basic (u : List Bool) : Set W :=
  {x | ∀ i, ∀ hi : i < u.length, bits x i = u[i]}

def sample (u : List Bool) : W := rows (fun i => u[i]?.getD false)

def word (x : W) (n : ℕ) := List.ofFn fun i : Fin n => bits x i

theorem rows_bits (x : W) : rows (bits x) = x := by
  funext i j
  simp [rows, bits]

theorem bits_sample (u : List Bool) (n : ℕ) :
    bits (sample u) n = u[n]?.getD false := by
  simp [sample, bits, rows]

theorem sample_mem (u : List Bool) : sample u ∈ basic u := by
  intro i hi
  rw [bits_sample, List.getElem?_eq_getElem hi]
  rfl

theorem mem_word (x : W) (n : ℕ) : x ∈ basic (word x n) := by
  intro i hi
  exact (List.getElem_ofFn (f := fun i : Fin n => bits x i) hi).symm

theorem basic_mono {u v : List Bool} (huv : u <+: v) : basic v ⊆ basic u := by
  intro x hx i hi
  exact (hx i (hi.trans_le huv.length_le)).trans (huv.getElem hi).symm

theorem prefix_word {x : W} {u : List Bool} (hx : x ∈ basic u) {n : ℕ} (hn : u.length ≤ n) :
    u <+: word x n := by
  refine List.prefix_iff_getElem.mpr ⟨by simpa [word] using hn, ?_⟩
  intro i hi
  exact (hx i hi).symm.trans (List.getElem_ofFn (f := fun i : Fin n => bits x i) _).symm

theorem basic_open (u : List Bool) : IsOpen (basic u) := by
  have hb : Continuous bits := continuous_pi fun n => continuous_apply_apply n.unpair.1 n.unpair.2
  have he : basic u = bits ⁻¹' PiNat.cylinder (bits (sample u)) u.length := by
    ext x
    rw [mem_preimage, PiNat.mem_cylinder_iff]
    exact ⟨fun hx i hi => (hx i hi).trans (sample_mem u i hi).symm,
      fun hx i hi => (hx i hi).trans (sample_mem u i hi)⟩
  rw [he]
  exact (PiNat.isOpen_cylinder (fun _ => Bool) _ _).preimage hb

/-- Every relative neighborhood contains a basic refinement around its point. -/
theorem refine_basic {V : Set W} (hV : IsOpen V) {x : W} (hx : x ∈ V)
    {u : List Bool} (hu : x ∈ basic u) :
    ∃ v : List Bool, u <+: v ∧ x ∈ basic v ∧ basic v ⊆ V := by
  have hr : Continuous rows := continuous_pi fun i => continuous_pi fun j =>
    continuous_apply (Nat.pair i j)
  have hx' : bits x ∈ rows ⁻¹' V := by rwa [mem_preimage, rows_bits]
  obtain ⟨_, ⟨a, n, rfl⟩, hxa, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open
      hx' (hV.preimage hr)
  rw [← PiNat.mem_cylinder_iff_eq.mp hxa] at hsub
  let m := max u.length n
  refine ⟨word x m, prefix_word hu (le_max_left _ _), mem_word _ _, ?_⟩
  intro y hy
  have hy' : bits y ∈ PiNat.cylinder (bits x) n := by
    refine PiNat.mem_cylinder_iff.mpr fun i hi => ?_
    have hi' : i < (word x m).length := by
      simpa [word, m] using hi.trans_le (le_max_right u.length n)
    exact (hy i hi').trans (mem_word x m i hi').symm
  simpa only [mem_preimage, rows_bits] using hsub hy'

/-- `d` marks pairs of finite words, one on the witness side and one
on the input side. The other entries of the code are immaterial. -/
def Listed (d : B) (s : List ℕ) (u : List Bool) : Prop := d (Encodable.encode (s, u)) = 1

structure Code (d : B) : Prop where
  root : ∃ u, Listed d [] u
  nested : ∀ s i u, Listed d (s ++ [i]) u → ∃ v, v <+: u ∧ Listed d s v
  dense : ∀ s u, Listed d s u → ∀ v, u <+: v →
    ∃ i w, v <+: w ∧ Listed d (s ++ [i]) w

def unionAt (d : B) (s : List ℕ) := ⋃ u ∈ {u | Listed d s u}, basic u

noncomputable def listAll (U : List ℕ → Set W) : B := by
  classical
  exact fun n => if ∃ (s : List ℕ) (u : List Bool),
    Encodable.encode (s,u) = n ∧ basic u ⊆ U s then 1 else 0

theorem listed_all {U : List ℕ → Set W} {s : List ℕ} {u : List Bool} :
    Listed (listAll U) s u ↔ basic u ⊆ U s := by
  classical
  unfold Listed listAll
  split
  · rename_i h
    obtain ⟨a, v, he, hsub⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Encodable.encode_injective he)
    exact iff_of_true rfl hsub
  · rename_i h
    exact iff_of_false (by decide) (fun hsub => h ⟨s, u, rfl, hsub⟩)

theorem code_of_scheme {U : List ℕ → Set W} (h : OpenScheme U) : Code (listAll U) := by
  constructor
  · obtain ⟨x, hx⟩ := h.root
    obtain ⟨v, _, _, hv⟩ := refine_basic (h.isOpen []) hx (mem_word x 0)
    exact ⟨v, listed_all.mpr hv⟩
  · intro s i u hu
    exact ⟨u, List.prefix_refl _, listed_all.mpr ((listed_all.mp hu).trans (h.nested s i))⟩
  · intro s u hu v huv
    have hv := listed_all.mp hu (basic_mono huv (sample_mem v))
    obtain ⟨x, hx, hi⟩ := mem_closure_iff.mp (h.dense s hv) _ (basic_open v) (sample_mem v)
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hi
    obtain ⟨w, hvw, _, hw⟩ := refine_basic (h.isOpen _) hxi hx
    exact ⟨i, w, hvw, listed_all.mpr hw⟩

theorem scheme_of_code {d : B} (h : Code d) : OpenScheme (unionAt d) := by
  constructor
  · obtain ⟨u, hu⟩ := h.root
    exact ⟨sample u, mem_iUnion₂.mpr ⟨u, hu, sample_mem _⟩⟩
  · intro s
    exact isOpen_biUnion fun u _ => basic_open u
  · intro s i x hx
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
    obtain ⟨v, hvu, hv⟩ := h.nested s i u hu
    exact mem_iUnion₂.mpr ⟨v, hv, basic_mono hvu hxu⟩
  · intro s x hx
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
    refine mem_closure_iff.mpr fun V hV hxV => ?_
    obtain ⟨v, huv, _, hv⟩ := refine_basic hV hxV hxu
    obtain ⟨i, w, hvw, hw⟩ := h.dense s u hu v huv
    exact ⟨sample w, hv (basic_mono hvw (sample_mem w)),
      mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨w, hw, sample_mem _⟩⟩⟩


def Test (c : W → B) (t : PR) (x : W) (s : List ℕ) : Prop :=
  run t (Nat.pair (pre (c x) s.length) (Encodable.encode s)) = 0

theorem test_closed {c : W → B} (hc : Continuous c) (t : PR) (s : List ℕ) :
    IsClosed {x | Test c t x s} :=
  isClosed_eq ((continuous_of_discreteTopology
    (f := fun n => run t (Nat.pair n (Encodable.encode s)))).comp
      ((continuous_pre s.length).comp hc)) continuous_const

theorem all_iff_samples {V : Set W} (hV : IsClosed V) (u : List Bool) :
    basic u ⊆ V ↔ ∀ v, u <+: v → sample v ∈ V := by
  refine ⟨fun h v huv => h (basic_mono huv (sample_mem _)), ?_⟩
  intro h x hx
  by_contra hn
  obtain ⟨v, huv, _, hv⟩ := refine_basic hV.isOpen_compl hn hx
  exact hv (sample_mem v) (h _ huv)

/-- The exact test with one code for the whole family of open sets. -/
theorem nonmeagre_code_iff {c : W → B} (hc : Continuous c) (t : PR) :
    ¬ IsMeagre {x | ∃ w : B, ∀ n, run t (Nat.pair (pre (c x) n) (pre w n)) = 0} ↔
      ∃ d : B, Code d ∧ ∀ s u, Listed d s u → basic u ⊆ {x | Test c t x s} := by
  have h := nonmeagre_prefix_iff (test_closed hc t)
  simp only [Test, List.length_ofFn] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨U, hU, hl⟩
    exact ⟨listAll U, code_of_scheme hU, fun s _ hu => (listed_all.mp hu).trans (hl s)⟩
  · rintro ⟨d, hd, hl⟩
    refine ⟨unionAt d, scheme_of_code hd, ?_⟩
    intro s x hx
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
    exact hl s u hu hxu

/-- Countable test for arbitrary continuous `c`. Only values of `c` on
the countable family of zero-padded samples enter the right-hand side. -/
theorem nonmeagre_samples_iff {c : W → B} (hc : Continuous c) (t : PR) :
    ¬ IsMeagre {x | ∃ w : B, ∀ n, run t (Nat.pair (pre (c x) n) (pre w n)) = 0} ↔
      ∃ d : B, Code d ∧ ∀ s u, Listed d s u → ∀ v, u <+: v → Test c t (sample v) s := by
  rw [nonmeagre_code_iff hc t]
  exact exists_congr fun _ => and_congr_right fun _ => forall_congr' fun s =>
    forall_congr' fun u => forall_congr' fun _ => all_iff_samples (test_closed hc t s) u

/-- An arithmetic test on two finite words and the initial segment of `y`
of length `s.length`. -/
def FiniteTest (t : PR) (y : B) (s : List ℕ) (v : List Bool) : Prop :=
  run t (Nat.pair
    (Encodable.encode (List.ofFn fun i : Fin s.length =>
      Nat.pair (v[i.val]?.getD false).toNat (y i)))
    (Encodable.encode s)) = 0

theorem finiteTest_iff (t : PR) (y : B) (s : List ℕ) (v : List Bool) {x : W}
    (hx : x ∈ basic v) (hv : s.length ≤ v.length) :
    FiniteTest t y s v ↔ Test (fun z => cp (z,y)) t x s := by
  have he : (fun i : Fin s.length => Nat.pair (v[i.val]?.getD false).toNat (y i)) =
      (fun i : Fin s.length => cp (x,y) i) := by
    funext i
    have hi := i.isLt.trans_le hv
    rw [List.getElem?_eq_getElem hi, ← hx i hi]
    rfl
  unfold FiniteTest Test pre
  rw [he]

theorem all_iff_finiteTest (t : PR) (y : B) (s : List ℕ) (u : List Bool) :
    basic u ⊆ {x | Test (fun z => cp (z,y)) t x s} ↔
      ∀ v, u <+: v → v.length = max u.length s.length → FiniteTest t y s v := by
  constructor
  · intro h v huv hv
    apply (finiteTest_iff t y s v (sample_mem v) (by rw [hv]; exact le_max_right _ _)).mpr
    exact h (basic_mono huv (sample_mem _))
  · intro h x hx
    let m := max u.length s.length
    have hm : (word x m).length = max u.length s.length := List.length_ofFn
    exact (finiteTest_iff t y s (word x m) (mem_word x m) (by rw [hm]; exact le_max_right _ _)).mp
      (h _ (prefix_word hx (le_max_left _ _)) hm)

/-- All quantifiers in this predicate range over natural numbers or
finite lists. The two reals `y` and `d` are parameters. -/
def Certificate (t : PR) (y d : B) : Prop :=
  Code d ∧ ∀ s u, Listed d s u →
    ∀ v, u <+: v → v.length = max u.length s.length → FiniteTest t y s v

theorem nonmeagre_cp_code_iff (t : PR) (y : B) :
    ¬ IsMeagre {x : W | ∃ w : B, ∀ n,
      run t (Nat.pair (pre (cp (x,y)) n) (pre w n)) = 0} ↔
      ∃ d : B, Certificate t y d := by
  have hc : Continuous (fun x : W => cp (x,y)) :=
    continuous_cp.comp (continuous_id.prodMk continuous_const)
  rw [nonmeagre_code_iff hc t]
  simp only [Certificate, all_iff_finiteTest]

/-- A single program works uniformly in `y` for the nonmeagre horizontal
sections of the supplied field. Only its positive projection is needed. -/
theorem nonmeagre_field_iff {P : W → Set B} (h : proj cp (fun p => p.2 ∈ P p.1)) :
    ∃ t : PR, ∀ y : B, ¬ IsMeagre {x : W | y ∈ P x} ↔ ∃ d : B, Certificate t y d := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, fun y => ?_⟩
  rw [← nonmeagre_cp_code_iff]
  have he : {x : W | y ∈ P x} = {x : W | ∃ w : B, ∀ n,
      run t (Nat.pair (pre (cp (x,y)) n) (pre w n)) = 0} := by
    ext x
    exact ht (x,y)
  rw [he]

end IU923.CategoryCode
