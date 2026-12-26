import IU921Ranks
open Set
namespace InvariantsUniversality.TypicalConstantSelection

variable {B : Word → Prop} {N : Tree}

theorem safe_bounds (h : Safe N B) (k : ℕ) :
    ∃ b : ℕ, ∀ t : Word, t.length = k+1 → B t → t.getD k 0 ≤ b := by
  by_contra! hn
  choose t hl hb he using hn
  let x := fun n => Encodable.encode (t n)
  apply h (k+1) x x
  intro i
  have eq : query (k+1) (trace2 x x (i+1)) i = t i := by
    simp [query,trace2,x]
  rw [Accept,eq]
  exact ⟨⟨by simp,fun _ => ⟨hl i,(he i).le⟩⟩,hb i⟩

def InTree (B : Word → Prop) (t : Word) : Prop := ∀ i ≤ t.length, B (t.take i)

theorem in_self {t : Word} (h : InTree B t) : B t := by simpa using h _ le_rfl

theorem finite_levels (h : Safe N B) (n : ℕ) :
    {t : Word | t.length = n ∧ InTree B t}.Finite := by
  induction n with
  | zero => exact (finite_singleton []).subset fun t ht => List.length_eq_zero_iff.mp ht.1
  | succ k ih =>
    obtain ⟨b,hb⟩ := safe_bounds h k
    apply ((ih.prod (finite_Iic b)).image (fun p => p.1 ++ [p.2])).subset
    rintro t ⟨ht,hh⟩
    have hk : k < t.length := by omega
    refine ⟨(t.take k,t.getD k 0),⟨⟨List.length_take_of_le hk.le,?_⟩,hb t ht (in_self hh)⟩,?_⟩
    · intro i hi
      have he := List.length_take_of_le hk.le
      change i ≤ (t.take k).length at hi
      rw [he] at hi
      change B ((t.take k).take i)
      rw [List.take_take,min_eq_left hi]
      exact hh i (hi.trans hk.le)
    · simp only [List.getD_eq_getElem t 0 hk,List.take_append_getElem,← ht,List.take_length]

theorem avoid_complement {S : Set Baire}
    (hn : ∀ x, x ∈ Sᶜ ↔ ∃ w : Baire, ∀ n, N (pref x n,pref w n))
    (h : Safe N B) {x : Baire} (hx : ∀ n, B (pref x n)) : x ∈ S := by
  by_contra neg
  obtain ⟨w,hw⟩ := (hn x).mp neg
  apply h 0 x w
  intro i
  refine ⟨⟨fun _ => ?_,fun ne => (ne rfl).elim⟩,?_⟩
  · rw [cut_trace _ _ (Nat.le_succ _)]
    exact hw i
  · simpa [query,trace2,ptake x (Nat.le_succ i)] using hx i

def Viable (B : Word → Prop) (s : Word) : Prop :=
  ∀ n : ℕ, ∃ t : Word, s <+: t ∧ n ≤ t.length ∧ InTree B t

theorem viable_mem {s : Word} (hs : Viable B s) : B s := by
  obtain ⟨t,ht,_,hi⟩ := hs 0
  exact (List.prefix_iff_eq_take.mp ht).symm ▸ hi _ ht.length_le

def Least (B : Word → Prop) (s : Word) (d : ℕ) : Prop :=
  Viable B (s ++ [d]) ∧ ∀ e < d, ¬ Viable B (s ++ [e])

theorem next_least (h : Safe N B) {s : Word} (hs : Viable B s) :
    ∃ d, Least B s d := by
  classical
  suffices ex : ∃ d, Viable B (s ++ [d]) from
    ⟨Nat.find ex,Nat.find_spec ex,fun _ he => Nat.find_min ex he⟩
  obtain ⟨b,hb⟩ := safe_bounds h s.length
  by_contra! neg
  unfold Viable at neg
  push Not at neg
  choose n hn using neg
  obtain ⟨m,hm⟩ := (finite_range (fun d : Fin (b+1) => n d.val)).bddAbove
  obtain ⟨t,ht,hl,hh⟩ := hs (max m (s.length+1))
  have hk : s.length < t.length := (le_max_right _ _).trans hl
  let d := t[s.length]
  have hd : d ≤ b := by
    have e := hb (t.take (s.length+1)) (List.length_take_of_le hk) (hh _ hk)
    rw [List.getD_eq_getElem _ _ (by simp [hk]),List.getElem_take] at e
    exact e
  apply hn d t _ ((hm (mem_range_self (f := fun d : Fin (b+1) => n d.val)
    ⟨d,Nat.lt_succ_of_le hd⟩)).trans ((le_max_left _ _).trans hl)) hh
  have he := List.prefix_iff_eq_take.mp ht
  exact (show s ++ [d] = t.take (s.length+1) from
    (congrArg (fun l => l ++ [d]) he).trans (List.take_append_getElem hk)) ▸
    List.take_prefix _ _

def Chosen (B : Word → Prop) (t : Word) : Prop :=
  ∀ i < t.length, Least B (t.take i) (t.getD i 0)

theorem choose_path (h : Safe N B) (hs : Viable B []) :
    ∃ y : Baire, (∀ n, B (pref y n)) ∧ ∀ n, Least B (pref y n) (y n) := by
  let R (s t : Word) := ∃ d, Least B s d ∧ t = s ++ [d]
  have step (s : Word) (hh : Viable B s) : ∃ t, Viable B t ∧ R s t := by
    obtain ⟨d,hd⟩ := next_least h hh
    exact ⟨_,hd.1,d,hd,rfl⟩
  obtain ⟨f,he,hf,hr⟩ := follow (R := R) (P := Viable B) hs step
  choose d hd eq using hr
  have ht (i : ℕ) : f i = pref d i := by
    induction i with
    | zero => exact he
    | succ i ih => rw [eq,ih]; simp [pref,List.range_succ]
  exact ⟨d,fun n => ht n ▸ viable_mem (hf n),fun n => ht n ▸ hd n⟩

theorem chosen_iff {y : Baire} (hy : ∀ n, Least B (pref y n) (y n)) (t : Word) :
    Chosen B t ↔ t = pref y t.length := by
  constructor
  · intro h
    have a (i : ℕ) (hi : i ≤ t.length) : t.take i = pref y i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have hh := h i hi
        rw [ih (Nat.le_of_succ_le hi),List.getD_eq_getElem _ _ hi] at hh
        have e : t[i] = y i := le_antisymm
          (le_of_not_gt fun he => hh.2 _ he (hy i).1)
          (le_of_not_gt fun he => (hy i).2 _ he hh.1)
        rw [List.take_succ_eq_append_getElem hi,ih (Nat.le_of_succ_le hi),e]
        simp [pref,List.range_succ]
    simpa using a t.length le_rfl
  · intro he i hi
    have eq := congrArg (List.take i) he
    have eq' := congrArg (fun l => List.getD l i 0) he
    rw [ptake _ hi.le] at eq
    change t.getD i 0 = (pref y t.length).getD i 0 at eq'
    rw [pref_getD _ _ hi] at eq'
    rw [eq,eq']
    exact hy i

end InvariantsUniversality.TypicalConstantSelection
