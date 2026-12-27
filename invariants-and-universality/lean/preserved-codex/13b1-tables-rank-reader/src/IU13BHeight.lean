import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! §13.B.1, lines 3412 and 3491. A family of trees with one tree for
each countable ordinal. A nonempty node is labelled by its last digit,
read in an enumeration of the initial segment at its root. -/
noncomputable section
namespace IU13B.Height
open Set Ordinal Cardinal
open scoped Classical

abbrev Index := (ω₁ : Ordinal.{0}).ToType
abbrev Word := List ℕ
abbrev Sequence := ℕ → ℕ

theorem size : #Index = ℵ₁ := by rw [mk_toType,card_omega]

theorem initial (a : Index) : (Iio a).Countable := by
  have h : (#Index).ord = typeLT Index := by rw [size,ord_aleph,type_toType]
  have lt := mk_Iio_lt a h
  rw [size] at lt
  exact mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp lt)

theorem large : ¬(univ : Set Index).Countable := by
  intro h
  have k := mk_le_aleph0_iff.mpr (countable_univ_iff.mp h)
  rw [size] at k
  exact (not_le.mpr aleph0_lt_aleph_one) k

theorem above {s : Set Index} (h : ¬ s.Countable) (a : Index) :
    ∃ b ∈ s, a < b := by
  by_contra! hn
  apply h
  exact ((initial a).insert a).mono fun b hb => (hn b hb).eq_or_lt.imp id id

theorem numbering (a : Index) : ∃ f : ℕ → Index, ∀ b < a, ∃ i, f i = b := by
  have h := (initial a).insert a
  obtain ⟨f,hf⟩ := h.exists_eq_range ⟨a,Or.inl rfl⟩
  exact ⟨f,fun _ k => (show _ ∈ range f by rw [← hf]; exact Or.inr k)⟩

def num (a : Index) := (numbering a).choose
def height (a : Index) (s : Word) : Index := (s.getLast?.map (num a)).getD a

theorem height_step (a : Index) (s : Word) (i : ℕ) :
    height a (s ++ [i]) = num a i := by simp [height]

def Good (a : Index) (s : Word) : Prop :=
  ∀ (u : Word) (i : ℕ), u ++ [i] <+: s → num a i < height a u

theorem root (a : Index) : Good a [] := by
  intro u i h
  simpa using h.length_le

theorem Good.step {a : Index} {s : Word} (g : Good a s) (i : ℕ)
    (hi : num a i < height a s) : Good a (s ++ [i]) := by
  intro u k h
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append s [i]) with hu | hu
  · exact g u k hu
  have len := h.length_le
  rcases lt_or_eq_of_le hu.length_le with lo | lo
  case inr => exact g u k (by rw [hu.eq_of_length lo])
  simp only [List.length_append,List.length_singleton] at len lo
  have eq := h.eq_of_length (by simp only [List.length_append,List.length_singleton]; omega)
  obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp eq
  exact hi

theorem Good.le {a : Index} {s : Word} (g : Good a s) : height a s ≤ a := by
  induction s using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton s i ih =>
    rw [height_step]
    exact (g s i (List.prefix_refl _)).le.trans
      (ih fun _ _ h => g _ _ (h.trans (List.prefix_append _ _)))

theorem Good.next {a : Index} {s : Word} (g : Good a s) {b : Index}
    (hb : b < height a s) : ∃ i, Good a (s ++ [i]) ∧ height a (s ++ [i]) = b := by
  obtain ⟨i,h⟩ := (numbering a).choose_spec b (hb.trans_le g.le)
  change num a i = b at h
  exact ⟨i,g.step i (h.symm ▸ hb),(height_step _ _ _).trans h⟩

def part (b : Sequence) (n : ℕ) := List.ofFn (fun i : Fin n => b i.val)

theorem part_step (b : Sequence) (n : ℕ) : part b (n+1) = part b n ++ [b n] := by
  rw [part,List.ofFn_succ_last]
  rfl

def code (e : Word ≃ ℕ) (a : Index) (i : ℕ) : Bool := decide (Good a (e.symm i))

theorem code_iff (e : Word ≃ ℕ) (a : Index) (s : Word) :
    code e a (e s) = true ↔ Good a s := by simp [code]

theorem hereditary (e : Word ≃ ℕ) (a : Index) (s t : Word)
    (h : s <+: t) (k : code e a (e t) = true) : code e a (e s) = true :=
  (code_iff _ _ _).mpr fun u i l => (code_iff _ _ _).mp k u i (l.trans h)

theorem no_branch (e : Word ≃ ℕ) (a : Index) :
    ¬∃ b : Sequence, ∀ n, code e a (e (part b n)) = true := by
  rintro ⟨b,hb⟩
  apply not_strictAnti_of_wellFoundedLT (fun n => height a (part b n))
  apply strictAnti_nat_of_succ_lt
  intro n
  have h := (code_iff _ _ _).mp (hb (n+1))
  rw [part_step] at h ⊢
  rw [height_step]
  exact h _ _ (List.prefix_refl _)

/-! A direct boundedness proof for this family. At a pair of finite
strings, keep the possible last ordinal labels of descending paths whose
tree codes have a continuous witness with the specified second prefix. -/
open MeasureTheory Filter Topology

variable (e : Word ≃ ℕ) (f : Sequence → ℕ → Bool)

def labels (s t : Word) : Set Index :=
  {b | ∃ (a : Index) (x : Sequence), f x = code e a ∧ part x t.length = t ∧
    Good a s ∧ height a s = b}

theorem prolong (s t : Word) (h : ¬(labels e f s t).Countable) :
    ∃ i j : ℕ, ¬(labels e f (s ++ [i]) (t ++ [j])).Countable := by
  by_contra! small
  apply large
  refine (countable_iUnion fun i => countable_iUnion fun j => small i j).mono ?_
  intro b _
  obtain ⟨_,⟨a,x,hx,ht,g,rfl⟩,hb⟩ := above h b
  obtain ⟨i,gi,hi⟩ := g.next hb
  refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨x t.length,a,x,hx,?_,gi,hi⟩⟩
  simp only [List.length_append,List.length_singleton,part_step]
  rw [ht]

theorem tracks (h : ¬(labels e f [] []).Countable) :
    ∃ b y : Sequence, ∀ n, ¬(labels e f (part b n) (part y n)).Countable := by
  let S := {p : Word × Word // ¬(labels e f p.1 p.2).Countable}
  have step (p : S) : ∃ u : ℕ × ℕ,
      ¬(labels e f (p.val.1 ++ [u.1]) (p.val.2 ++ [u.2])).Countable := by
    obtain ⟨i,j,k⟩ := prolong e f _ _ p.property
    exact ⟨(i,j),k⟩
  choose u hu using step
  let v (p : S) : S := ⟨(p.val.1 ++ [(u p).1], p.val.2 ++ [(u p).2]),hu p⟩
  let q (n : ℕ) : S := Nat.rec ⟨([],[]),h⟩ (fun _ p => v p) n
  let b := fun n => (u (q n)).1
  let y := fun n => (u (q n)).2
  refine ⟨b,y,fun n => ?_⟩
  have eq : (q n).val = (part b n,part y n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change ((q n).val.1 ++ [b n],(q n).val.2 ++ [y n]) = _
      rw [part_step,part_step,ih]
  have k := (q n).property
  rw [eq] at k
  exact k

theorem part_prefix (b : Sequence) {m n : ℕ} (h : m ≤ n) : part b m <+: part b n := by
  induction n,h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => rw [part_step]; exact ih.trans (List.prefix_append _ _)

theorem diagonal_limit {x : ℕ → Sequence} {y : Sequence}
    (h : ∀ n, part (x n) n = part y n) : Tendsto x atTop (𝓝 y) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with n hn
  have k := congrArg (fun l : Word => l[i]?) (h n)
  simpa [part,hn] using k.symm

theorem branch_of_large (hf : Continuous f)
    (h : ¬(labels e f [] []).Countable) :
    ∃ y b : Sequence, ∀ m, f y (e (part b m)) = true := by
  obtain ⟨b,y,hb⟩ := tracks e f h
  have each (n : ℕ) : ∃ x : Sequence, part x n = part y n ∧ f x (e (part b n)) = true ∧
      ∀ m ≤ n, f x (e (part b m)) = true := by
    have ne : (labels e f (part b n) (part y n)).Nonempty := by
      by_contra he
      exact hb n (by rw [Set.not_nonempty_iff_eq_empty.mp he]; exact countable_empty)
    obtain ⟨_,a,x,hx,k,g,_⟩ := ne
    refine ⟨x,?_,?_,?_⟩
    · simpa [part] using k
    · rw [hx]; exact (code_iff _ _ _).mpr g
    · intro m hm
      rw [hx]
      exact hereditary _ _ _ _ (part_prefix b hm) ((code_iff _ _ _).mpr g)
  choose x hx using each
  refine ⟨y,b,fun m => ?_⟩
  have hlim := hf.continuousAt.tendsto.comp (diagonal_limit fun n => (hx n).1)
  have he := tendsto_pi_nhds.mp hlim (e (part b m))
  refine tendsto_nhds_unique he (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact ((hx n).2.2 m hn).symm

theorem bounded {D : Set (ℕ → Bool)} (hd : AnalyticSet D)
    (no : ∀ z ∈ D, ¬ ∃ b : Sequence, ∀ n, z (e (part b n)) = true) :
    {a | code e a ∈ D}.Countable := by
  rw [AnalyticSet] at hd
  rcases hd with rfl | ⟨u,hu,rfl⟩
  · simp
  by_contra hn
  have h : ¬(labels e u [] []).Countable := by
    apply mt (fun k => Set.Countable.mono (s₂ := labels e u [] []) ?_ k) hn
    rintro a ⟨x,hx⟩
    exact ⟨a,x,hx,rfl,root _,rfl⟩
  obtain ⟨y,b,k⟩ := branch_of_large e u hu h
  exact no _ ⟨y,rfl⟩ ⟨b,k⟩

end IU13B.Height
