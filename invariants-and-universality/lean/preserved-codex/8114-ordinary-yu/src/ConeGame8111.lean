import IUPrintedFiniteSupport871
import LNGraphs
import LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.BorelDeterminacy

open Set MeasureTheory Descriptive Tree GaleStewartGame
open scoped ENNReal Stream'.Discrete
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode)
open InvariantsUniversality.Chapter8.LocalSelection (enumBanCode enumBanCode_encode)
open InvariantsUniversality.Chapter8.RawRepresentations (QuotientCarrier)
open InvariantsUniversality.Chapter8.DegreeObstructions (ActualDegrees actualDegree)
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)

namespace InvariantsUniversality.Chapter8.ConeGame8111
noncomputable section

abbrev Run := ℕ → ℕ

def readAt (r : Run) (k : ℕ) : ℕ :=
  ((Stream'.take (k+1) r)[k]?).getD 0

theorem readAt_eq (r : Run) (k : ℕ) : readAt r k = r k := by
  exact congrArg (fun o : Option ℕ => o.getD 0) (Stream'.getElem?_take_succ k r)

theorem prefix_measurable (k : ℕ) :
    Measurable[_, ⊤] (fun r : Run => Stream'.take k r) := by
  let _ : MeasurableSpace (List ℕ) := ⊤
  have ho (s : Stream' ℕ) : IsOpen {r : Stream' ℕ | r.take k = s.take k} := by
    convert Stream'.Discrete.principalOpen_isOpen (s.take k) using 1
    ext r
    rw [mem_ofPred_eq, Stream'.Discrete.principalOpen_iff_restrict, Stream'.length_take, eq_comm]
  apply measurable_to_countable
  intro s
  exact IsOpen.measurableSet (α := Run) (ho s)

theorem readAt_measurable (k : ℕ) : Measurable (fun r : Run => readAt r k) :=
  (measurable_from_top (f := fun t : List ℕ => (t[k]?).getD 0)).comp (prefix_measurable (k+1))

def cap (q η : ℚ) : ℕ → ℝ≥0∞
  | 0 => ENNReal.ofReal q
  | n+1 => ENNReal.ofReal ((η / 4^(n+1) : ℚ) : ℝ)

def reply (b : Bool) (C : ClopenCode) : ℕ := 2 * Encodable.encode C + b.toNat

def legal (q η : ℚ) (k a : ℕ) : Prop :=
  if k = 0 then ∃ C : ClopenCode, a = Encodable.encode C ∧ fairHaar C.carrier ≤ cap q η 0
  else if k % 2 = 1 then ∃ b : Bool, a = b.toNat
  else ∃ b C, a = reply b C ∧ fairHaar C.carrier ≤ cap q η (k/2)

variable {q η : ℚ}

theorem legal_bit (n a : ℕ) : legal q η (2*n+1) a ↔ ∃ b : Bool, a = b.toNat := by
  simp only [legal, show 2*n+1 ≠ 0 by omega, show (2*n+1)%2 = 1 by omega, ite_false, ite_true]

theorem legal_reply (n a : ℕ) : legal q η (2*(n+1)) a ↔
    ∃ b C, a = reply b C ∧ fairHaar C.carrier ≤ cap q η (n+1) := by
  simp only [legal, show 2*(n+1) ≠ 0 by omega, show 2*(n+1)%2 ≠ 1 by omega,
    show 2*(n+1)/2 = n+1 by omega, ite_false]

def board (q η : ℚ) : Descriptive.tree ℕ :=
  ⟨{s : List ℕ | ∀ (t : List ℕ) (a : ℕ), t ++ [a] <+: s → legal q η t.length a},
    fun _ _ h t a ht => h t a (ht.trans (List.prefix_append _ _))⟩

theorem root_mem : [] ∈ board q η := by
  intro t a h
  have := h.length_le
  simp at this

theorem snoc {s : List ℕ} {a : ℕ} :
    s ++ [a] ∈ board q η ↔ s ∈ board q η ∧ legal q η s.length a := by
  refine ⟨fun h => ⟨Tree.mem_of_append h, h s a List.prefix_rfl⟩, ?_⟩
  rintro ⟨hs, ha⟩ t b hp
  rcases List.prefix_concat_iff.mp hp with he | ht
  · obtain ⟨rfl, he⟩ := List.append_inj' he rfl
    obtain rfl := by simpa using he
    exact ha
  · exact hs t b ht

theorem opening (a : ℕ) : [a] ∈ board q η ↔
    ∃ C : ClopenCode, a = Encodable.encode C ∧ fairHaar C.carrier ≤ ENNReal.ofReal q := by
  change [] ++ [a] ∈ board q η ↔ _
  rw [snoc, and_iff_right root_mem]
  rfl

theorem empty_code : Encodable.encode (∅ : ClopenCode) = 0 := by
  change encodeMultiset (0 : Multiset Word) = 0
  simp [encodeMultiset]

theorem extend_zero {s : List ℕ} (hs : s ∈ board q η) : s ++ [0] ∈ board q η := by
  have h (n : ℕ) : fairHaar (∅ : ClopenCode).carrier ≤ cap q η n := by
    simp [ClopenCode.carrier]
  refine snoc.mpr ⟨hs, ?_⟩
  unfold legal
  split
  · exact ⟨∅, empty_code.symm, h 0⟩
  split
  · exact ⟨false, rfl⟩
  · exact ⟨false, ∅, by simp [reply, empty_code], h _⟩

theorem pruned : Tree.IsPruned (board q η) := fun s => ⟨⟨0, extend_zero s.prop⟩⟩

def bit (a : ℕ) : Bool := decide (a % 2 = 1)
def unpack (n a : ℕ) : ClopenCode := enumBanCode (if n = 0 then a else a / 2)

theorem bit_inverse (b : Bool) : bit b.toNat = b := by cases b <;> rfl

theorem reply_inverse (n : ℕ) (b : Bool) (C : ClopenCode) :
    bit (reply b C) = b ∧ unpack (n+1) (reply b C) = C := by
  have hb : b.toNat < 2 := by cases b <;> decide
  have hm : reply b C % 2 = b.toNat := by unfold reply; omega
  have hd : reply b C / 2 = Encodable.encode C := by unfold reply; omega
  constructor
  · unfold bit
    rw [hm]
    cases b <;> rfl
  · simp [unpack, hd, enumBanCode_encode]

def x (r : Run) : Tape := fun n => bit (readAt r (2*n+1))
def z (r : Run) : Tape := fun n => bit (readAt r (2*(n+1)))
def ban (r : Run) (n : ℕ) : ClopenCode := unpack n (readAt r (2*n))

theorem legal_read (r : Tree.body (board q η)) (k : ℕ) : legal q η k (r.val.get k) := by
  have h := Tree.take_mem_body r.prop (k+1)
  rw [Stream'.take_succ'] at h
  simpa only [Stream'.length_take] using (snoc.mp h).2

theorem records (r : Tree.body (board q η)) :
    r.val.get 0 = Encodable.encode (ban r.val 0) ∧
    (∀ n, r.val.get (2*n+1) = (x r.val n).toNat) ∧
    (∀ n, r.val.get (2*(n+1)) = reply (z r.val n) (ban r.val (n+1))) ∧
    ∀ n, fairHaar (ban r.val n).carrier ≤ cap q η n := by
  have hi : r.val.get 0 = Encodable.encode (ban r.val 0) ∧
      fairHaar (ban r.val 0).carrier ≤ cap q η 0 := by
    have h := legal_read r 0
    simp only [legal, ite_true] at h
    obtain ⟨C, he, hc⟩ := h
    have hB : ban r.val 0 = C :=
      (congrArg enumBanCode ((readAt_eq _ _).trans he)).trans (enumBanCode_encode C)
    rw [hB]
    exact ⟨he, hc⟩
  have hr (n : ℕ) : r.val.get (2*(n+1)) = reply (z r.val n) (ban r.val (n+1)) ∧
      fairHaar (ban r.val (n+1)).carrier ≤ cap q η (n+1) := by
    obtain ⟨b, C, he, hc⟩ := (legal_reply n _).mp (legal_read r _)
    have he' : readAt r.val (2*(n+1)) = reply b C := (readAt_eq _ _).trans he
    have hz : z r.val n = b := (congrArg bit he').trans (reply_inverse n b C).1
    have hB : ban r.val (n+1) = C :=
      (congrArg (unpack (n+1)) he').trans (reply_inverse n b C).2
    rw [hz, hB]
    exact ⟨he, hc⟩
  refine ⟨hi.1, ?_, fun n => (hr n).1, ?_⟩
  · intro n
    obtain ⟨b, he⟩ := (legal_bit n _).mp (legal_read r _)
    have he' : readAt r.val (2*n+1) = b.toNat := (readAt_eq _ _).trans he
    have hx : x r.val n = b := (congrArg bit he').trans (bit_inverse b)
    rw [hx, he]
  · rintro (_ | n)
    · exact hi.2
    · exact (hr n).2

theorem realizes (X Z : Tape) (B : ℕ → ClopenCode)
    (hB : ∀ n, fairHaar (B n).carrier ≤ cap q η n) :
    ∃ r : Tree.body (board q η), x r.val = X ∧ z r.val = Z ∧ ban r.val = B := by
  let s : Stream' ℕ := fun k => if k = 0 then Encodable.encode (B 0)
    else if k%2 = 1 then (X (k/2)).toNat else reply (Z (k/2-1)) (B (k/2))
  have hx (n : ℕ) : s.get (2*n+1) = (X n).toNat := by
    simp only [s, Stream'.get, show 2*n+1 ≠ 0 by omega, show (2*n+1)%2 = 1 by omega,
      show (2*n+1)/2 = n by omega, ite_false, ite_true]
  have hz (n : ℕ) : s.get (2*(n+1)) = reply (Z n) (B (n+1)) := by
    simp only [s, Stream'.get, show 2*(n+1) ≠ 0 by omega, show 2*(n+1)%2 ≠ 1 by omega,
      show 2*(n+1)/2 = n+1 by omega, Nat.add_sub_cancel, ite_false]
  have h (k : ℕ) : legal q η k (s.get k) := by
    by_cases h0 : k = 0
    · subst k
      exact ⟨B 0, rfl, hB 0⟩
    by_cases ho : k%2 = 1
    · obtain ⟨n, rfl⟩ : ∃ n, k = 2*n+1 := ⟨k/2, by omega⟩
      exact (legal_bit n _).mpr ⟨X n, hx n⟩
    · obtain ⟨n, rfl⟩ : ∃ n, k = 2*(n+1) := ⟨k/2-1, by omega⟩
      exact (legal_reply n _).mpr ⟨Z n, B (n+1), hz n, hB _⟩
  have ht (k : ℕ) : s.take k ∈ board q η := by
    induction k with
    | zero => exact root_mem
    | succ k ih =>
      rw [Stream'.take_succ', snoc, Stream'.length_take]
      exact ⟨ih, h k⟩
  refine ⟨⟨s, Tree.mem_body_of_take 0 _ _ (fun k _ => ht k)⟩, ?_, ?_, ?_⟩
  · funext n
    exact (congrArg bit ((readAt_eq _ _).trans (hx n))).trans (bit_inverse _)
  · funext n
    exact (congrArg bit ((readAt_eq _ _).trans (hz n))).trans (reply_inverse n _ _).1
  · funext n
    cases n with
    | zero =>
      change enumBanCode (readAt s 0) = B 0
      rw [readAt_eq]
      exact enumBanCode_encode _
    | succ n =>
      exact (congrArg (unpack (n+1)) ((readAt_eq _ _).trans (hz n))).trans (reply_inverse n _ _).2

abbrev Family := QuotientCarrier ActualDegrees → Set Tape

def witness (A : Family) (r : Run) (y : Tape) : Prop :=
  y ∈ A (actualDegree (join (x r, z r))) ∧ ∀ n, y ∉ (ban r n).carrier

def success (A : Family) (r : Run) : Prop :=
  (A (actualDegree (join (x r, z r))) \ ⋃ n, (ban r n).carrier).Nonempty

theorem success_iff (A : Family) (r : Run) : success A r ↔ ∃ y, witness A r y := by
  simp [success, Set.Nonempty, witness]

theorem avoids_measurable (n : ℕ) :
    MeasurableSet {p : Run × Tape | p.2 ∉ (ban p.1 n).carrier} := by
  have he : {p : Run × Tape | p.2 ∉ (ban p.1 n).carrier} =
      ⋃ a : ℕ, {p : Run × Tape | readAt p.1 (2*n) = a} ∩
        {p | p.2 ∉ (unpack n a).carrier} := by
    ext p
    simp [ban]
  rw [he]
  refine MeasurableSet.iUnion fun a => MeasurableSet.inter ?_ ?_
  · exact (measurableSet_singleton a).preimage ((readAt_measurable (2*n)).comp measurable_fst)
  · exact ((unpack n a).carrier_clopen.2.measurableSet.compl).preimage measurable_snd

variable {A : Family}
  (hB : MeasurableSet {p : Tape × Tape | p.2 ∈ A (actualDegree p.1)})
  (hc : ∀ u : Tape, (A (actualDegree u)).Countable)

include hB in
theorem witness_borel : MeasurableSet {p : Run × Tape | witness A p.1 p.2} := by
  have hx : Measurable x := Measurable.of_eval fun n =>
    (measurable_of_countable bit).comp (readAt_measurable (2*n+1))
  have hz : Measurable z := Measurable.of_eval fun n =>
    (measurable_of_countable bit).comp (readAt_measurable (2*(n+1)))
  have hj : Measurable (fun r => join (x r, z r)) := join_continuous.measurable.comp (hx.prodMk hz)
  refine (hB.preimage ((hj.comp measurable_fst).prodMk measurable_snd)).inter ?_
  change MeasurableSet {p : Run × Tape | ∀ n, p.2 ∉ (ban p.1 n).carrier}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter avoids_measurable

include hc in
theorem witness_countable (r : Run) : {y | witness A r y}.Countable :=
  (hc (join (x r, z r))).mono fun _ h => h.1

include hB hc in
theorem success_borel : MeasurableSet {r : Run | success A r} := by
  obtain ⟨G, hm, hi, _, hu⟩ :=
    LusinNovikov.exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections
      (witness_borel hB) (witness_countable hc)
  have he : {r : Run | success A r} =
      Prod.fst '' {p : Run × Tape | witness A p.1 p.2} := by
    ext r
    simp [success_iff, Set.mem_image]
  rw [he, ← hu, Set.image_iUnion]
  exact MeasurableSet.iUnion fun i => (hm i).image_of_measurable_injOn measurable_fst (hi i)

def game (q η : ℚ) (A : Family) : GaleStewartGame.Game ℕ where
  tree := board q η
  payoff := {r | ¬ success A r.val}

private theorem pull_first {E U V : Type} [TopologicalSpace E] [TopologicalSpace U]
    [TopologicalSpace V] [MeasurableSpace U] [MeasurableSpace V] [BorelSpace (U × V)]
    {f : E → U} (hf : Continuous f) (P : U → V → Prop)
    (hP : MeasurableSet {p : U × V | P p.1 p.2}) :
    MeasurableSet[borel _] {p : E × V | P (f p.1) p.2} := by
  let _ : MeasurableSpace (E × V) := borel _
  let _ : BorelSpace (E × V) := ⟨rfl⟩
  have h : Continuous (fun p : E × V => (f p.1, p.2)) :=
    (hf.comp continuous_fst).prodMk continuous_snd
  exact hP.preimage h.measurable

include hB in
theorem legal_witness_borel :
    MeasurableSet[borel _] {p : Tree.body (board q η) × Tape | witness A p.1.val p.2} := by
  let f : Tree.body (board q η) → Run := fun r => r.val
  have hf : Continuous f := continuous_subtype_val
  exact pull_first hf (witness A) (witness_borel hB)

include hB hc in
theorem game_borel : MeasurableSet[borel _] (game q η A).payoff := by
  let _ : MeasurableSpace (Tree.body (board q η)) := borel _
  let _ : BorelSpace (Tree.body (board q η)) := ⟨rfl⟩
  let f : Tree.body (board q η) → Run := fun r => r.val
  have h : Continuous f := continuous_subtype_val
  have hm : Measurable f := h.measurable
  exact ((success_borel hB hc).preimage hm).compl

def Follows {T : Descriptive.tree ℕ} {p : Player} (S : Strategy T p) (r : Tree.body T) : Prop :=
  ∀ (t : T) (a : ℕ), r.val ∈ Stream'.Discrete.principalOpen (t.val ++ [a]) →
    ∀ h : IsPosition t.val p, a = (S t h).val

theorem follows_iff {T : Descriptive.tree ℕ} {p : Player} (S : Strategy T p) (r : Tree.body T) :
    Follows S r ↔ r.val ∈ Tree.body S.pre.subtree := by
  constructor
  · intro h v hv
    refine ⟨r.prop v hv, ?_⟩
    intro t a ht hp
    exact Set.mem_singleton_iff.mpr (Tree.ExtensionsAt.ext
      (h ⟨t, Tree.mem_of_append (Tree.mem_of_prefix ht (r.prop v hv))⟩ a
        (Stream'.Discrete.principalOpen_mono ht hv) hp))
  · intro h t a ha hp
    obtain ⟨_, he⟩ := h _ ha
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp (he List.prefix_rfl hp))

theorem order (r : Stream' ℕ) (n : ℕ) :
    IsPosition (r.take (2*n)) .zero ∧ IsPosition (r.take (2*n+1)) .one := by
  simp only [IsPosition, Stream'.length_take, Player.zero_toNat, Player.one_toNat]
  omega

def WinsI (q η : ℚ) (A : Family) : Prop :=
  ∃ S : Strategy (board q η) .one, ∀ r : Tree.body (board q η), Follows S r → success A r.val

def WinsII (q η : ℚ) (A : Family) : Prop :=
  ∃ S : Strategy (board q η) .zero, ∀ r : Tree.body (board q η), Follows S r → ¬ success A r.val

include hB hc in
theorem determined (q η : ℚ) : WinsI q η A ∨ WinsII q η A := by
  obtain ⟨p, S, hw⟩ := GaleStewartGame.borel_determinacy (G := game q η A)
    (game_borel hB hc) pruned
  cases p with
  | zero =>
    refine Or.inr ⟨S, ?_⟩
    intro r hr
    obtain ⟨w, h, he⟩ := hw ((follows_iff S r).mp hr)
    change ¬ success A w.val at h
    rwa [he] at h
  | one =>
    refine Or.inl ⟨S, ?_⟩
    intro r hr
    obtain ⟨w, h, he⟩ := hw ((follows_iff S r).mp hr)
    change ¬¬ success A w.val at h
    rw [he] at h
    exact not_not.mp h

include hB hc in
theorem winsI_of_no_winning_II (hII : ¬ WinsII q η A) : WinsI q η A :=
  (determined hB hc q η).resolve_right hII

end
end InvariantsUniversality.Chapter8.ConeGame8111
