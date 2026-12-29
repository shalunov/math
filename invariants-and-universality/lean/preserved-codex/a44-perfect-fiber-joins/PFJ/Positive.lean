import Martin.Computability.OracleSimulation
import Martin.Computability.Topology
import Martin.Measure.Approximation

/-!
# The relativized positive-probability lemma

We use the KH oracle model and fair product measure. All certificates are
finite. One cylinder describing a *set* of prefixes is hardwired into the
machine. It suffices to find a majority among the extensions in this set,
so there is no need to select one particular prefix of high density.

For an input n, search over a common prefix length and a common fuel bound.
Count successful finite simulations for each possible bit and compare
twice the count with the total number of eligible words. The oracle used
by this search is exactly the fixed base.
-/

open Martin Martin.Computability Martin.Computability.OracleSimulation
open MeasureTheory Set Filter Encodable
open scoped ENNReal symmDiff

namespace PFJ.Positive

abbrev Word := List ℕ

def pref (x : Oracle) : ℕ → Word := oraclePrefix (fun k ↦ bit (x k))

def words : ℕ → List Word :=
  Nat.rec [[]] (fun _ L ↦ L.map (· ++ [0]) ++ L.map (· ++ [1]))

theorem words_primrec : Primrec words :=
  Primrec.nat_rec₁ [[]] (Primrec.list_append.comp
    (Primrec.list_map Primrec.snd
      (Primrec.list_append.comp Primrec.snd (Primrec.const [0])).to₂)
    (Primrec.list_map Primrec.snd
      (Primrec.list_append.comp Primrec.snd (Primrec.const [1])).to₂)).to₂

theorem nodup_words (m : ℕ) : (words m).Nodup := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    change ((words m).map (· ++ [0]) ++ (words m).map (· ++ [1])).Nodup
    apply List.Nodup.append (ih.map (fun _ _ e ↦ List.append_cancel_right e))
      (ih.map (fun _ _ e ↦ List.append_cancel_right e))
    rw [List.disjoint_iff_ne]
    intro x hx y hy h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    have he : ([0] : List ℕ) = [1] := List.append_inj_right' h rfl
    contradiction

theorem pref_succ (x : Oracle) (m : ℕ) : pref x (m+1) = pref x m ++ [bit (x m)] := by
  simp [pref, oraclePrefix, List.range_succ]

theorem pref_eq_iff {x y : Oracle} {m : ℕ} :
    pref x m = pref y m ↔ ∀ i < m, x i = y i := by
  constructor
  · intro e i hi
    have h := congrArg (fun l : List ℕ ↦ l[i]?) e
    simp [pref, oraclePrefix, List.getElem?_range hi] at h
    cases hx : x i <;> cases hy : y i <;> simp_all
  · intro h
    exact List.map_congr_left fun i hi ↦ congrArg bit (h _ (List.mem_range.mp hi))

theorem pref_mem_words (x : Oracle) (m : ℕ) : pref x m ∈ words m := by
  induction m with
  | zero => simp [pref, oraclePrefix, words]
  | succ m ih =>
    rw [pref_succ]
    change _ ∈ (words m).map (· ++ [0]) ++ (words m).map (· ++ [1])
    cases h : x m
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

theorem exists_pref_of_mem_words {m : ℕ} {w : Word} (hw : w ∈ words m) :
    ∃ x, pref x m = w := by
  induction m generalizing w with
  | zero =>
    simp [words] at hw
    exact ⟨fun _ ↦ false, hw.symm⟩
  | succ m ih =>
    have extend {v : Word} (hv : v ∈ words m) (b : Bool) :
        ∃ x, pref x (m+1) = v ++ [bit b] := by
      obtain ⟨x, rfl⟩ := ih hv
      let y := Function.update x m b
      have he : pref y m = pref x m :=
        pref_eq_iff.mpr fun _ h ↦ Function.update_of_ne h.ne _ _
      refine ⟨y, ?_⟩
      rw [pref_succ, he]
      simp [y]
    change w ∈ (words m).map (· ++ [0]) ++ (words m).map (· ++ [1]) at hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact extend hv false
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact extend hv true

theorem pref_mass {m : ℕ} {w : Word} (hw : w ∈ words m) :
    MeasurableSet {x | pref x m = w} ∧
    fairCoin.real {x | pref x m = w} = (1 / 2 : ℝ) ^ m := by
  obtain ⟨y, rfl⟩ := exists_pref_of_mem_words hw
  have he : {x | pref x m = pref y m} =
      (↑(Finset.range m) : Set ℕ).pi (fun i ↦ {y i}) := by
    ext x
    simp [pref_eq_iff, Set.mem_pi]
  rw [he]
  refine ⟨.pi (Finset.range m).countable_toSet (fun _ _ ↦ measurableSet_singleton _), ?_⟩
  rw [measureReal_def, fairCoin, MeasureTheory.Measure.infinitePi_pi _
    (fun _ _ ↦ measurableSet_singleton _)]
  simp

def count (m : ℕ) (f : Word → Bool) := ((words m).filter f).length

theorem count_mass (m : ℕ) (f : Word → Bool) :
    fairCoin.real {x | f (pref x m) = true} = (count m f : ℝ) * (1 / 2 : ℝ) ^ m := by
  let T := ((words m).filter f).toFinset
  let A := fun w ↦ {x | pref x m = w}
  have ht (w : Word) (hw : w ∈ T) : w ∈ words m :=
    (List.mem_filter.mp (List.mem_toFinset.mp hw)).1
  have he : {x | f (pref x m) = true} = ⋃ w ∈ T, A w := by
    ext x
    simp [A, T, pref_mem_words]
  have hd : (↑T : Set Word).PairwiseDisjoint A := by
    intro u _ v _ huv
    exact disjoint_left.mpr fun _ hu hv ↦ huv (Eq.trans (Eq.symm hu) hv)
  rw [he, measureReal_biUnion_finset hd (fun w hw ↦ (pref_mass (ht w hw)).1)]
  have hcard : T.card = count m f :=
    List.toFinset_card_of_nodup ((nodup_words m).filter _)
  rw [Finset.sum_congr rfl (fun w hw ↦ (pref_mass (ht w hw)).2)]
  simp [hcard]

theorem prim_count {X : Type} [Primcodable X] {m : X → ℕ}
    {f : X → Word → Bool} (hm : Primrec m) (hf : Primrec₂ f) :
    Primrec (fun x ↦ count (m x) (f x)) := by
  have hp : PrimrecRel (fun w x ↦ f x w = true) :=
    Primrec.eq.comp (hf.comp Primrec.snd Primrec.fst) (Primrec.const true)
  apply (Primrec.list_length.comp
    (hp.listFilter.comp (words_primrec.comp hm) Primrec.id)).of_eq
  intro x
  simp [count]

/-- A fixed primitive recursive test for a hardwired finite union of cylinders. -/
def eligible (M : ℕ) (T : List Word) (w : Word) : Bool := decide (w.take M ∈ T)

theorem eligible_primrec (M : ℕ) (T : List Word) : Primrec (eligible M T) := by
  have h : PrimrecPred (fun w : Word ↦ ∃ u ∈ T, u = w.take M) :=
    Primrec.eq.exists_mem_list.comp (Primrec.const T)
      (Primrec.list_take.comp (Primrec.const M) Primrec.id)
  exact (h.of_eq (q := fun w ↦ w.take M ∈ T) (fun _ ↦ by simp)).decide

theorem cylinder_test (I : Finset ℕ) (S : Set (I → Bool)) :
    ∃ (M : ℕ) (T : List Word), ∀ x m, M ≤ m →
        (eligible M T (pref x m) = true ↔ x ∈ cylinder I S) := by
  classical
  let M := I.sup id + 1
  let T := (words M).toFinset.filter (fun w ↦ ∃ y ∈ cylinder I S, pref y M = w)
  refine ⟨M, T.toList, ?_⟩
  intro x m h
  have he : (pref x m).take M = pref x M := by
    simp only [pref, oraclePrefix, ← List.map_take, List.take_range, min_eq_left h]
  simp only [eligible, decide_eq_true_eq, he, Finset.mem_toList, T, Finset.mem_filter,
    List.mem_toFinset, pref_mem_words, true_and]
  constructor
  · rintro ⟨y, hy, heq⟩
    have hI : I.restrict y = I.restrict x :=
      funext fun i ↦ pref_eq_iff.mp heq i (Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2))
    change I.restrict x ∈ S
    rw [← hI]
    exact hy
  · exact fun hx ↦ ⟨x, hx, rfl⟩

theorem dense_cylinder {H : Set Oracle} (hH : MeasurableSet H) (hp : fairCoin H ≠ 0) :
    ∃ (C : Set Oracle) (M : ℕ) (T : List Word),
      (∀ x m, M ≤ m → (eligible M T (pref x m) = true ↔ x ∈ C)) ∧
      fairCoin.real C / 2 < fairCoin.real (C ∩ H) := by
  have hpos : 0 < fairCoin.real H :=
    ENNReal.toReal_pos hp (measure_ne_top _ _)
  obtain ⟨I, S, _, hsmall⟩ := Martin.Measure.exists_cylinder_measureReal_symmDiff_lt
    (μ := fairCoin) hH (show 0 < fairCoin.real H / 2 by positivity)
  obtain ⟨M, T, ht⟩ := cylinder_test I S
  let C : Set Oracle := cylinder I S
  refine ⟨C, M, T, ht, ?_⟩
  have hsub : H ⊆ (C ∩ H) ∪ (C ∆ H) := by
    intro x hx
    by_cases h : x ∈ C
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr (Or.inr ⟨hx, h⟩)
  have hh := (measureReal_mono (μ := fairCoin) hsub).trans (measureReal_union_le _ _)
  have hc : fairCoin.real (C \ H) ≤ fairCoin.real (C ∆ H) :=
    measureReal_mono (fun _ h ↦ Or.inl h)
  change fairCoin.real (C ∆ H) < _ at hsmall
  linarith [measureReal_inter_add_sdiff (μ := fairCoin) (s := C) hH]

/-- Strictly more than a threshold of points eventually satisfy a test.
Some single stage of the test already exceeds that threshold. -/
theorem stage_mass {H : Set Oracle} {p : ℝ} (h : p < fairCoin.real H)
    {A : ℕ → Set Oracle} (he : ∀ x ∈ H, ∃ m, ∀ n ≥ m, x ∈ A n) (M : ℕ) :
    ∃ m ≥ M, p < fairCoin.real (A m) := by
  let B (m : ℕ) := {x | ∀ n ≥ m, x ∈ A n}
  have hmono : Monotone B := fun _ _ hij _ hx n hn ↦ hx n (hij.trans hn)
  have hsub : H ⊆ ⋃ m, B m := fun x hx ↦ mem_iUnion.mpr (he x hx)
  have hp := h.trans_le (measureReal_mono hsub)
  have ht := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop (μ := fairCoin) hmono)
  obtain ⟨m, hm, ht'⟩ := ((eventually_ge_atTop M).and (ht.eventually (lt_mem_nhds hp))).exists
  exact ⟨m, hm, lt_of_lt_of_le ht' (measureReal_mono (s₁ := B m) fun _ hx ↦ hx m le_rfl)⟩

/-- The even and odd input oracles are both undefined past their prefixes. -/
def partialPair (p : Word × Word) (i : ℕ) : Part ℕ :=
  lookup (cond i.bodd p.2 p.1) (i / 2)

theorem partialPair_partrec : Partrec₂ partialPair :=
  lookup_partrec.comp
    (Primrec.cond (Primrec.nat_bodd.comp Primrec.snd)
      (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)).to_comp
    (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)).to_comp

abbrev Code := Nat.Partrec.Code

def Compiles (e : OracleCode) (c : Code) : Prop :=
  ∀ p n, c.eval (encode (p, n)) = OracleCode.eval (partialPair p) e n

theorem compile (e : OracleCode) : ∃ c, Compiles e c := by
  obtain ⟨c, hc⟩ := partrec_code (OracleCode.eval_partrec partialPair_partrec e)
  exact ⟨c, fun p n ↦ hc (p,n)⟩

theorem finite_approximation {e : OracleCode} {c : Code} (hc : Compiles e c)
    (z r : Oracle) (n : ℕ) :
    Approximates (OracleCode.eval (oracleFunction (join z r)) e n)
      (fun m ↦ c.eval (encode ((pref z m, pref r m), n))) := by
  rw [funext fun m ↦ hc (pref z m, pref r m) n]
  refine OracleCode.eval_approximates (gs := fun m ↦ partialPair (pref z m, pref r m))
    (fun i ↦ ?_) e n
  cases h : i.bodd
  · simpa only [oracleFunction, Computability.join, h, Bool.false_eq_true, ite_false, partialPair, Bool.cond_false,
      pref] using prefix_approximates (fun k ↦ bit (z k)) (i / 2)
  · simpa only [oracleFunction, Computability.join, h, ite_true, partialPair, Bool.cond_true, pref] using
      prefix_approximates (fun k ↦ bit (r k)) (i / 2)

/-- The finite test inspects just the hardwired cylinder, prefix and fuel. -/
def accepts (M : ℕ) (T : List Word) (c : Code) (n t a : ℕ) (u v : Word) : Bool :=
  decide (eligible M T v = true ∧ c.evaln t (encode ((u, v), n)) = some a)

def passes (M : ℕ) (T : List Word) (c : Code) (n m t a : ℕ) (u : Word) : Prop :=
  count m (eligible M T) < 2 * count m (accepts M T c n t a u)

instance (M : ℕ) (T : List Word) (c : Code) (n m t a : ℕ) (u : Word) :
    Decidable (passes M T c n m t a u) := by
  unfold passes
  infer_instance

theorem passes_iff {C : Set Oracle} {M : ℕ} {T : List Word}
    (ht : ∀ x m, M ≤ m → (eligible M T (pref x m) = true ↔ x ∈ C))
    (c : Code) (n m t a : ℕ) (u : Word) (hm : M ≤ m) :
    passes M T c n m t a u ↔ fairCoin.real C / 2 <
      fairCoin.real {r | r ∈ C ∧ c.evaln t (encode ((u, pref r m), n)) = some a} := by
  have h₁ : fairCoin.real C = count m (eligible M T) * (1 / 2 : ℝ) ^ m := by
    convert count_mass m (eligible M T) using 2
    ext x
    exact (ht x m hm).symm
  have h₂ : {r | r ∈ C ∧ c.evaln t (encode ((u, pref r m), n)) = some a} =
      {r | accepts M T c n t a u (pref r m) = true} := by
    ext r
    simp only [accepts, Set.mem_ofPred_eq, decide_eq_true_eq, ht r m hm]
  rw [h₁, h₂, count_mass, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ (2 : ℝ),
    ← mul_assoc, mul_lt_mul_iff_left₀ (show (0 : ℝ) < (1 / 2 : ℝ) ^ m by positivity)]
  unfold passes
  norm_cast

def width (M s : ℕ) := M + (Nat.unpair (Nat.unpair s).2).1
def fuel (s : ℕ) := (Nat.unpair (Nat.unpair s).2).2
def guess (s : ℕ) := (Nat.unpair s).1

def report (M : ℕ) (T : List Word) (c : Code) (n s : ℕ) (u : Word) : Option ℕ :=
  if passes M T c n (width M s) (fuel s) (guess s) u then some (guess s) else none

theorem width_primrec (M : ℕ) : Primrec (width M) :=
  Primrec.nat_add.comp (Primrec.const M)
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))

theorem report_primrec (M : ℕ) (T : List Word) (c : Code) {X : Type} [Primcodable X]
    {n s : X → ℕ} {u : X → Word} (hn : Primrec n) (hs : Primrec s) (hu : Primrec u) :
    Primrec (fun x ↦ report M T c (n x) (s x) (u x)) := by
  have hm := (width_primrec M).comp hs
  have ht : Primrec (fun x ↦ fuel (s x)) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hs)))
  have ha : Primrec (fun x ↦ guess (s x)) := Primrec.fst.comp (Primrec.unpair.comp hs)
  have h₁ : Primrec (fun x ↦ count (width M (s x)) (eligible M T)) :=
    prim_count hm ((eligible_primrec M T).comp Primrec.snd).to₂
  have h₂ : Primrec (fun x ↦ count (width M (s x))
      (accepts M T c (n x) (fuel (s x)) (guess (s x)) (u x))) := by
    apply prim_count hm
    have he := Nat.Partrec.Code.primrec_evaln.comp
      (((ht.comp Primrec.fst).pair (Primrec.const c)).pair
        (Primrec.encode.comp (((hu.comp Primrec.fst).pair (Primrec.snd (β := Word))).pair
          (hn.comp Primrec.fst))))
    exact (PrimrecPred.and
      (Primrec.eq.comp ((eligible_primrec M T).comp Primrec.snd) (Primrec.const true))
      (Primrec.eq.comp he (Primrec.option_some.comp (ha.comp Primrec.fst)))).decide
  exact Primrec.ite (Primrec.nat_lt.comp h₁ (Primrec.nat_mul.comp (Primrec.const 2) h₂))
    (Primrec.option_some.comp ha) (Primrec.const none)

def procedure (z : Oracle) (M : ℕ) (T : List Word) (c : Code) (n s : ℕ) : Option ℕ :=
  report M T c n s (pref z (width M s))

/-- The finite-stage algorithm is recursive relative to the base oracle.
Only the length of the required base prefix depends on the stage. -/
theorem procedure_recursive (z : Oracle) (M : ℕ) (T : List Word) (c : Code) :
    Nat.RecursiveIn {oracleFunction z}
      (fun i ↦ Part.some (encode (procedure z M T c (Nat.unpair i).1 (Nat.unpair i).2))) := by
  have hp := total_comp (prefix_recursive (fun k ↦ bit (z k)))
    (total_primrec ((width_primrec M).comp (Primrec.snd.comp Primrec.unpair)))
  have he := Primrec.encode.comp (report_primrec M T c
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
    (Primrec.option_getD_default.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))))
  exact (total_comp (total_primrec he) (total_pair (total_primrec Primrec.id) hp)).of_eq
    (fun i ↦ by simp [procedure, pref])

/-- Each successful finite test finds the right answer because more than half
of the eligible oracles produce the entire target tape. -/
theorem procedure_sound {z w : Oracle} {e : OracleCode} {c : Code}
    (hc : Compiles e c) {C : Set Oracle} {M : ℕ} {T : List Word}
    (ht : ∀ x m, M ≤ m → (eligible M T (pref x m) = true ↔ x ∈ C))
    (hd : fairCoin.real C / 2 < fairCoin.real (C ∩
      {r | OracleCode.eval (oracleFunction (join z r)) e = oracleFunction w}))
    (n s a : ℕ) (ha : a ∈ procedure z M T c n s) : a = bit (w n) := by
  unfold procedure report at ha
  split at ha
  case isFalse => simp at ha
  case isTrue h =>
    have he : a = guess s := Option.mem_def.mp ha |>.symm |> Option.some.inj
    subst a
    let H := {r | OracleCode.eval (oracleFunction (join z r)) e = oracleFunction w}
    have hm : M ≤ width M s := Nat.le_add_right _ _
    have ht' := (passes_iff ht _ _ _ _ _ _ hm).mp h
    by_contra hbad
    have hs : {r | r ∈ C ∧ c.evaln (fuel s)
          (encode ((pref z (width M s), pref r (width M s)), n)) = some (guess s)} ⊆ C \ H := by
      intro r hr
      refine ⟨hr.1, fun hgood ↦ ?_⟩
      have hreal := (finite_approximation hc z r n).1 (width M s) (guess s)
        (Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hr.2))
      change OracleCode.eval (oracleFunction (join z r)) e = oracleFunction w at hgood
      rw [hgood] at hreal
      exact hbad (Part.mem_some_iff.mp hreal)
    have hmH : MeasurableSet H :=
      OracleCode.success_measurable e _ _ (measurable_join measurable_const measurable_id)
        measurable_const
    have hh := ht'.trans_le (measureReal_mono hs)
    change fairCoin.real C / 2 < fairCoin.real (C ∩ H) at hd
    linarith [measureReal_inter_add_sdiff (μ := fairCoin) (s := C) hmH]

/-- First raise the shared prefix length, then raise the fuel bound.
Both steps use continuity from below, with no computable convergence rate. -/
theorem procedure_complete {z w : Oracle} {e : OracleCode} {c : Code}
    (hc : Compiles e c) {C : Set Oracle} {M : ℕ} {T : List Word}
    (ht : ∀ x m, M ≤ m → (eligible M T (pref x m) = true ↔ x ∈ C))
    (hd : fairCoin.real C / 2 < fairCoin.real (C ∩
      {r | OracleCode.eval (oracleFunction (join z r)) e = oracleFunction w}))
    (n : ℕ) : ∃ s a, a ∈ procedure z M T c n s := by
  let a := bit (w n)
  let E (m : ℕ) := {r | r ∈ C ∧ a ∈ c.eval (encode ((pref z m, pref r m), n))}
  obtain ⟨m, hm, hp⟩ : ∃ m ≥ M, fairCoin.real C / 2 < fairCoin.real (E m) := by
    refine stage_mass hd ?_ M
    intro r hr
    have hfull : a ∈ OracleCode.eval (oracleFunction (join z r)) e n := by
      rw [show OracleCode.eval (oracleFunction (join z r)) e = oracleFunction w from hr.2]
      exact Part.mem_some _
    obtain ⟨j, hj⟩ := (finite_approximation hc z r n).2 _ hfull
    exact ⟨j, fun k hk ↦ ⟨hr.1, hj k hk⟩⟩
  let F (t : ℕ) := {r | r ∈ C ∧ c.evaln t (encode ((pref z m, pref r m), n)) = some a}
  obtain ⟨t, _, hf⟩ : ∃ t ≥ 0, fairCoin.real C / 2 < fairCoin.real (F t) := by
    refine stage_mass hp ?_ 0
    intro r hr
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hr.2
    exact ⟨k, fun t hkt ↦ ⟨hr.1, Option.mem_def.mp (Nat.Partrec.Code.evaln_mono hkt hk)⟩⟩
  have htest := (passes_iff ht c n m t a (pref z m) hm).mpr hf
  refine ⟨Nat.pair a (Nat.pair (m-M) t), a, ?_⟩
  simp [procedure, report, width, fuel, guess, Nat.add_sub_of_le hm, htest]

theorem positive_for_code (z w : Oracle) (e : OracleCode)
    (h : fairCoin {r | OracleCode.eval (oracleFunction (join z r)) e = oracleFunction w} ≠ 0) :
    Reduces w z := by
  obtain ⟨C, M, T, ht, hd⟩ := dense_cylinder (OracleCode.success_measurable e _ _
    (measurable_join measurable_const measurable_id) measurable_const) h
  obtain ⟨c, hc⟩ := compile e
  exact (reduces_iff_recursiveIn _ _).mpr (total_search (procedure_recursive z M T c)
    (fun n ↦ bit (w n)) (procedure_sound hc ht hd) (procedure_complete hc ht hd))

/-- If the target real is computable with positive probability from a fixed
oracle and a fresh fair tape, the fixed oracle alone computes it. -/
theorem positive_probability (z w : Oracle)
    (h : fairCoin {r | Reduces w (join z r)} ≠ 0) : Reduces w z := by
  by_contra hw
  apply h
  let E := fun e ↦ {r | OracleCode.eval (oracleFunction (join z r)) e = oracleFunction w}
  have hz : fairCoin (⋃ e, E e) = 0 := measure_iUnion_null fun e ↦
    by_contra fun hp ↦ hw (positive_for_code z w e hp)
  refine measure_mono_null ?_ hz
  intro r hr
  exact mem_iUnion.mpr ((OracleCode.turingReducible_iff_exists_code _ _).mp hr)

end PFJ.Positive
