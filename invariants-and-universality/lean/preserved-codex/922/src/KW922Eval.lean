import Mathlib.Computability.RE

namespace InvariantsUniversality.Effective.KW922Eval

open Nat (pair)

section Syntax

open Encodable Denumerable Nat.Partrec

abbrev W := ℕ → ℕ → Bool
abbrev Y := ℕ → ℕ
abbrev Q := ℕ → ℕ → Option Bool
abbrev Bits := ℕ → Bool

/- Words are stored newest letter first. 0 is the empty word. -/
def child (a i : ℕ) := Nat.pair i a + 1

theorem child_word (s : List ℕ) (i : ℕ) : child (encode s) i = encode (i :: s) := rfl

theorem word_child (a i : ℕ) :
    ofNat (List ℕ) (child a i) = i :: ofNat (List ℕ) a := by
  simpa only [← child_word, encode_ofNat] using ofNat_encode (i :: ofNat (List ℕ) a)

theorem child_pr : Primrec₂ child :=
  Primrec.nat_add.comp (Primrec₂.natPair.comp Primrec.snd Primrec.fst) (Primrec.const 1)

def run (n a t : ℕ) := Code.evaln t (ofNat Code n) a

theorem run_pr : Primrec fun p : ℕ × ℕ × ℕ => run p.1 p.2.1 p.2.2 :=
  Code.primrec_evaln.comp (((Primrec.snd.comp Primrec.snd).pair
    ((Primrec.ofNat Code).comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd))

def Labels (n : ℕ) (l : Y) := ∀ a, ∃ t, run n a t = some (l a)

theorem labels_eval (n : ℕ) (l : Y) :
    Labels n l ↔ ∀ a, l a ∈ (ofNat Code n).eval a :=
  forall_congr' fun _ => Code.evaln_complete.symm

theorem Labels.unique {n : ℕ} {l m : Y} (h : Labels n l) (g : Labels n m) : l = m :=
  funext fun a => Part.mem_unique ((labels_eval n l).mp h a) ((labels_eval n m).mp g a)

theorem label_indices (l : Y) : (∃ n, Labels n l) ↔ Computable l := by
  rw [Computable, Partrec.nat_iff, Code.exists_code]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨ofNat Code n, funext fun a => Part.ext fun b => ?_⟩
    have ha := (labels_eval n l).mp h a
    exact ⟨fun hb => Part.mem_some_iff.mpr (Part.mem_unique hb ha),
      fun hb => (Part.mem_some_iff.mp hb).symm ▸ ha⟩
  · rintro ⟨c, hc⟩
    refine ⟨encode c, (labels_eval _ _).mpr fun a => ?_⟩
    simp [hc]

/- Label 0 means absent, 1 complement, 2 union.
   Label 3 + pair j b tests the clopen cylinder y j = b. -/
def Branch (d i : ℕ) := (d = 1 ∧ i = 0) ∨ d = 2

def Shape (l : Y) := l 0 ≠ 0 ∧ ∀ a i, l (child a i) ≠ 0 ↔ Branch (l a) i

def Below (l : Y) (b a : ℕ) := ∃ i, b = child a i ∧ Branch (l a) i

def NoPath (l : Y) := ¬ ∃ f : Y, ∀ k, ∃ i,
  f (k+1) = child (f k) i ∧ l (f (k+1)) ≠ 0

theorem wf_iff {l : Y} (h : Shape l) : WellFounded (Below l) ↔ NoPath l := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  · rintro he ⟨f, hf⟩
    refine he.false ⟨f, fun k => ?_⟩
    obtain ⟨i, hi, hn⟩ := hf k
    exact ⟨i, hi, (h.2 _ _).mp (hi ▸ hn)⟩
  · refine fun hn => ⟨fun ⟨f, hf⟩ => hn ⟨f, fun k => ?_⟩⟩
    obtain ⟨i, hi, hb⟩ := hf k
    exact ⟨i, hi, hi.symm ▸ (h.2 _ _).mpr hb⟩

def Valid (n : ℕ) := ∃ l, Labels n l ∧ Shape l ∧ NoPath l

theorem valid_test (n : ℕ) : Valid n ↔
    (∀ a, ∃ d t, run n a t = some d) ∧ ∀ l, Labels n l → Shape l ∧ NoPath l := by
  constructor
  · rintro ⟨l, hl, h⟩
    exact ⟨fun a => ⟨_, hl a⟩, fun m hm => hl.unique hm ▸ h⟩
  · rintro ⟨ht, hu⟩
    choose l hl using ht
    exact ⟨l, hl, hu l hl⟩

def Rule (d : ℕ) (y : Y) (v : Bits) (i : ℕ) :=
  (d = 1 ∧ v 0 ≠ true) ∨ (d = 2 ∧ v i = true) ∨
  (3 ≤ d ∧ y (d - 3).unpair.1 = (d - 3).unpair.2)

def Coherent (l y : Y) (v : Bits) := ∀ a,
  v a = true ↔ ∃ i, Rule (l a) y (fun j => v (child a j)) i

theorem rule_ext {d i : ℕ} {v w : Bits} {y : Y}
    (h : ∀ j, Branch d j → v j = w j) :
    Rule d y v i ↔ Rule d y w i := by
  unfold Rule
  by_cases hc : d = 1
  · simp [hc, h 0 (.inl ⟨hc, rfl⟩)]
  by_cases hu : d = 2
  · simp [hu, h i (.inr hu)]
  simp [hc, hu]

theorem unique_eval {l y : Y} (hw : WellFounded (Below l)) : ∃! v, Coherent l y v := by
  classical
  let step := fun (a : ℕ) (recVal : ∀ b, Below l b a → Bool) =>
    decide (∃ i, Rule (l a) y
      (fun j => if h : Branch (l a) j then recVal (child a j) ⟨j, rfl, h⟩ else false) i)
  let v := hw.fix (C := fun _ => Bool) step
  have hv : Coherent l y v := by
    intro a
    conv => lhs; lhs; unfold v; rw [WellFounded.fix_eq]
    unfold step
    rw [decide_eq_true_iff]
    exact exists_congr fun _ => rule_ext fun j hj => dite_eq_left hj
  refine ⟨v, hv, fun w hw' => funext fun a => ?_⟩
  induction a using hw.induction with
  | h a ih =>
    rw [Bool.eq_iff_iff, hw' a, hv a]
    exact exists_congr fun _ => rule_ext fun j hj => ih _ ⟨j, rfl, hj⟩

end Syntax

section Values

def Eval (n : ℕ) (y : Y) (v : Bits) :=
  ∃ l, Labels n l ∧ Shape l ∧ Coherent l y v

def Holds (n : ℕ) (y : Y) := ∃ v, Eval n y v ∧ v 0 = true

variable {n : ℕ} {y : Y}

theorem Valid.unique (h : Valid n) (y : Y) : ∃! v, Eval n y v := by
  obtain ⟨l, hl, hs, hp⟩ := h
  obtain ⟨v, hv, hu⟩ := unique_eval (y := y) ((wf_iff hs).mpr hp)
  refine ⟨v, ⟨l, hl, hs, hv⟩, ?_⟩
  rintro w ⟨m, hm, _, hw⟩
  exact hu w (hm.unique hl ▸ hw)

theorem root_iff (h : Valid n) {v : Bits} (hv : Eval n y v) : Holds n y ↔ v 0 = true := by
  constructor
  · rintro ⟨w, hw, hw0⟩
    exact (h.unique y).unique hw hv ▸ hw0
  exact fun ht => ⟨v, hv, ht⟩

def lane (z : Y) (j i : ℕ) := z (pair j i)
def join (s : ℕ → Y) (k : ℕ) := s k.unpair.1 k.unpair.2

@[simp] theorem lane_join (s : ℕ → Y) (j : ℕ) : lane (join s) j = s j := by
  funext i
  simp [lane, join]

def val (z : Y) (g a : ℕ) := lane z 2 (pair g a) == 1

/- One label and clock per address, one value and selected child per query/address. -/
def Check (n : ℕ) (I : ℕ → Y) (z : Y) (g a i : ℕ) :=
  let l := lane z 0
  let v := val z g
  let R := Rule (l a) (I g) (fun j => v (child a j))
  run n a (lane z 1 a) = some (l a) ∧ l 0 ≠ 0 ∧
  (l (child a i) ≠ 0 ↔ Branch (l a) i) ∧
  (v a = true → R (lane z 3 (pair g a))) ∧ (R i → v a = true)

def Audit (n : ℕ) (I : ℕ → Y) (z : Y) := ∀ g a i, Check n I z g a i

variable {I : ℕ → Y} {z : Y}

theorem Audit.eval (h : Audit n I z) (g : ℕ) : Eval n (I g) (val z g) := by
  refine ⟨lane z 0, fun a => ⟨_, (h g a 0).1⟩, ⟨(h g 0 0).2.1,
    fun a i => (h g a i).2.2.1⟩, fun a => ⟨fun ht =>
      ⟨_, (h g a 0).2.2.2.1 ht⟩, ?_⟩⟩
  rintro ⟨i, hi⟩
  exact (h g a i).2.2.2.2 hi

theorem Valid.table (h : Valid n) (I : ℕ → Y) (b : Y) :
    ∃ z, Audit n I z ∧ lane z 4 = b := by
  classical
  obtain ⟨l, hl, hs, hp⟩ := h
  choose t ht using hl
  choose v hv using fun g => (unique_eval (y := I g) ((wf_iff hs).mpr hp)).exists
  have sel : ∀ g a, ∃ i, v g a = true →
      Rule (l a) (I g) (fun j => v g (child a j)) i := by
    intro g a
    by_cases h : v g a = true
    · obtain ⟨i, hi⟩ := (hv g a).mp h
      exact ⟨i, fun _ => hi⟩
    exact ⟨0, fun p => (h p).elim⟩
  choose j hj using sel
  let s : ℕ → Y
    | 0 => l
    | 1 => t
    | 2 => join fun g a => (v g a).toNat
    | 3 => join j
    | _ => b
  have e : val (join s) = v := by
    funext g a
    simp only [val, lane_join]
    change (join (fun g a => (v g a).toNat) (pair g a) == 1) = v g a
    simp [join]
  refine ⟨join s, fun g a i => ?_, by rw [lane_join]; rfl⟩
  simp only [Check, e, lane_join]
  exact ⟨ht a, hs.1, hs.2 a i, by simpa [s, join] using hj g a,
    fun hi => (hv g a).mpr ⟨i, hi⟩⟩

def Witness (n : ℕ) (y : Y) (b : Bool) (z : Y) :=
  Audit n (fun _ => y) z ∧ val z 0 0 = b

theorem polarities (h : Valid n) (y : Y) (b : Bool) :
    (Holds n y ↔ b = true) ↔ ∃ z, Witness n y b z := by
  constructor
  · intro e
    obtain ⟨z, hz, _⟩ := h.table (fun _ => y) id
    exact ⟨z, hz, Bool.eq_iff_iff.mpr ((root_iff h (hz.eval 0)).symm.trans e)⟩
  · rintro ⟨z, hz, rfl⟩
    exact root_iff h (hz.eval 0)

end Values

section Graph

def column (c j : ℕ) := pair c j
def cell (r k : ℕ) := pair r k
def query (r k s : ℕ) := pair (cell r k) s

def Condition (q : Q) := ∀ r c m, ∃ j ≥ m, q r (column c j) = none

def D (q : Q) : Set W := {x | ∃ R, ∀ r ≥ R, ∃ K, ∀ k ≥ K,
  q r k = none ∨ q r k = some (x r k)}

def tag : Option Bool → ℕ
  | none => 0
  | some b => b.toNat + 1

def probe (g : ℕ) : Y := fun _ => g

def Decodes (n : ℕ) (q : Q) := Valid n ∧
  ∀ r k s, Holds n (probe (query r k s)) ↔ s = tag (q r k)

def Hit (z : Y) (r k s : ℕ) := val z (query r k s) 0 = true

def CellOK (z : Y) (r k s t : ℕ) :=
  (Hit z r k 0 ∨ Hit z r k 1 ∨ Hit z r k 2) ∧
  (Hit z r k s → s ≤ 2) ∧ (Hit z r k s → Hit z r k t → s = t)

def Graph (z : Y) := ∀ r k s t, CellOK z r k s t

def recover (z : Y) : Q := fun r k =>
  if val z (query r k 0) 0 then none else some (val z (query r k 2) 0)

variable {n : ℕ} {q : Q} {z : Y}

theorem Decodes.hit (h : Decodes n q) (hz : Audit n probe z) (r k s : ℕ) :
    Hit z r k s ↔ s = tag (q r k) :=
  (root_iff h.1 (hz.eval _)).symm.trans (h.2 r k s)

theorem Decodes.graph (h : Decodes n q) (hz : Audit n probe z) : Graph z := by
  intro r k s t
  simp only [CellOK, h.hit hz]
  cases q r k with
  | none => simp [tag]; omega
  | some b => cases b <;> simp [tag] <;> omega

theorem Decodes.recover (h : Decodes n q) (hz : Audit n probe z) : recover z = q := by
  funext r k
  have h0 := h.hit hz r k 0
  have h2 := h.hit hz r k 2
  unfold Hit at h0 h2
  unfold KW922Eval.recover
  cases e : q r k with
  | none => simp [e, tag] at h0; simp [h0]
  | some b => cases b <;> simp [e, tag] at h0 h2 <;> simp [h0, h2]

theorem Decodes.unique {p : Q} (h : Decodes n q) (g : Decodes n p) : q = p := by
  obtain ⟨_, hz, _⟩ := h.1.table probe id
  exact (h.recover hz).symm.trans (g.recover hz)

theorem graph_iff (h : Valid n) (hz : Audit n probe z) :
    Graph z ↔ Decodes n (recover z) := by
  refine ⟨fun hg => ⟨h, fun r k s => ?_⟩, fun hd => hd.graph hz⟩
  have self : Hit z r k (tag (recover z r k)) := by
    unfold recover
    split
    · assumption
    · rename_i h0
      cases ht : val z (query r k 2) 0 with
      | true => exact ht
      | false =>
        rcases (hg r k 0 0).1 with hn | hf | ht'
        · exact (h0 hn).elim
        · exact hf
        · exact (Bool.false_ne_true (ht.symm.trans ht')).elim
  rw [root_iff h (hz.eval _)]
  exact ⟨fun hs => (hg r k s _).2.2 hs self, fun e => e.symm ▸ self⟩

theorem condition_iff (h : Decodes n q) (hz : Audit n probe z) :
    Condition q ↔ ∀ r c m, ∃ j ≥ m, Hit z r (column c j) 0 := by
  have e (v : Option Bool) : 0 = tag v ↔ v = none := by
    cases v <;> simp [tag]
  simp only [Condition, h.hit hz, e]

theorem column_pr : Primrec₂ column := Primrec₂.natPair
theorem cell_pr : Primrec₂ cell := Primrec₂.natPair

def flat (x : W) (p : ℕ) := (x p.unpair.1 p.unpair.2).toNat

def Pass (u z : Y) (r k : ℕ) :=
  lane z 4 0 ≤ r → lane z 4 (r+1) ≤ k →
  Hit z r k 0 ∨ Hit z r k (u (cell r k) + 1)

theorem pass_iff (h : Decodes n q) (hz : Audit n probe z) (x : W) (r k : ℕ) :
    Pass (flat x) z r k ↔ (lane z 4 0 ≤ r → lane z 4 (r+1) ≤ k →
      q r k = none ∨ q r k = some (x r k)) := by
  simp only [Pass, h.hit hz, flat, cell, Nat.unpair_pair]
  cases q r k with
  | none => simp [tag]
  | some b => cases b <;> cases x r k <;> simp [tag]

def Accept (n : ℕ) (u z : Y) :=
  Audit n probe z ∧ Graph z ∧ ∀ r k, Pass u z r k

def U (n : ℕ) (x : W) := ∀ z, ¬ Accept n (flat x) z

theorem accepts_iff (h : Decodes n q) (x : W) :
    (∃ z, Accept n (flat x) z) ↔ x ∈ D q := by
  classical
  constructor
  · rintro ⟨z, ha, _, hp⟩
    exact ⟨lane z 4 0, fun r hr => ⟨lane z 4 (r+1), fun k hk =>
      (pass_iff h ha x r k).mp (hp r k) hr hk⟩⟩
  · rintro ⟨R, hR⟩
    have ht : ∀ r, ∃ K, R ≤ r → ∀ k ≥ K, q r k = none ∨ q r k = some (x r k) := by
      intro r
      by_cases hr : R ≤ r
      · obtain ⟨K, hK⟩ := hR r hr
        exact ⟨K, fun _ => hK⟩
      exact ⟨0, fun p => (hr p).elim⟩
    choose K hK using ht
    obtain ⟨z, ha, hb⟩ := h.1.table probe (Nat.casesOn · R K)
    refine ⟨z, ha, h.graph ha, fun r k => (pass_iff h ha x r k).mpr ?_⟩
    rw [hb]
    exact fun hr => hK r hr k

theorem U_iff (h : Decodes n q) (x : W) : U n x ↔ x ∉ D q :=
  not_exists.symm.trans (not_congr (accepts_iff h x))

end Graph

section Range

def listing (d : Y) (a : ℕ) :=
  let p := (a-1).unpair
  bif a == 0 then 2 else bif p.2 == 0 then pair 0 (pair p.1 (d p.1)) + 3 else 0

theorem listing_comp {d : Y} (hd : Computable d) : Computable (listing d) := by
  have p := Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
  have j := (Primrec.fst.comp p).to_comp
  have v := Primrec₂.natPair.to_comp.comp j (hd.comp j)
  have leaf := Primrec₂.natPair.to_comp.comp (Computable.const 0) v
  exact Computable.cond (Primrec.beq.comp Primrec.id (Primrec.const 0)).to_comp
    (Computable.const 2) (Computable.cond
      (Primrec.beq.comp (Primrec.snd.comp p) (Primrec.const 0)).to_comp
      (Primrec.nat_add.to_comp.comp leaf (Computable.const 3)) (Computable.const 0))

theorem listing_child (d : Y) (a i : ℕ) :
    listing d (child a i) = if a = 0 then pair 0 (pair i (d i)) + 3 else 0 := by
  simp [listing, child, Bool.cond_eq_ite]

theorem listing_valid {d : Y} {n : ℕ} (h : Labels n (listing d)) : Valid n := by
  refine ⟨_, h, ⟨by change 2 ≠ 0; decide, ?_⟩, ?_⟩
  · intro a i
    rw [listing_child]
    cases a with
    | zero => simp [Branch, listing]
    | succ b => simp [Branch, listing, Bool.cond_eq_ite]; split <;> omega
  · rintro ⟨f, hf⟩
    obtain ⟨i, hi, _⟩ := hf 0
    obtain ⟨j, hj, hn⟩ := hf 1
    rw [hj, listing_child, hi] at hn
    simp [child] at hn

theorem computable_decodes (q : Q)
    (h : Computable fun p : ℕ => tag (q p.unpair.1 p.unpair.2)) :
    ∃ n, Decodes n q := by
  let d := fun p : ℕ => tag (q p.unpair.1 p.unpair.2)
  obtain ⟨n, hn⟩ := (label_indices (listing d)).mpr (listing_comp h)
  have hv := listing_valid hn
  refine ⟨n, hv, fun r k s => ?_⟩
  obtain ⟨v, he⟩ := (hv.unique (probe (query r k s))).exists
  rw [root_iff hv he]
  obtain ⟨l, hl, _, hc⟩ := he
  rw [hl.unique hn] at hc
  have leaf (i : ℕ) : v (child 0 i) = true ↔ query r k s = pair i (d i) := by
    rw [hc, listing_child]
    simp [Rule, probe]
  rw [hc, show listing d 0 = 2 from rfl]
  simp [Rule, leaf, query, cell, Nat.pair_eq_pair, d]

end Range

section Prefix

def cut (z : ℕ → ℕ) (m : ℕ) : List ℕ := (List.range m).map z

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- A primitive recursive prefix computation with an exact use bound on each input. -/
structure Read (f : ℕ → (ℕ → ℕ) → α) where
  eval : ℕ × List ℕ → Option α
  pr : Primrec eval
  bound : ∀ k z, ∃ b : ℕ, ∀ m,
    eval (k, cut z m) = if b ≤ m then some (f k z) else none

namespace Read

variable {f : ℕ → (ℕ → ℕ) → α} {g : ℕ → (ℕ → ℕ) → β}

def var : Read (fun k _ => k) :=
  ⟨_, Primrec.option_some.comp Primrec.fst, fun _ _ => ⟨0, by simp⟩⟩

def const (a : α) : Read (fun _ _ => a) :=
  ⟨_, Primrec.const (some a), fun _ _ => ⟨0, by simp⟩⟩

def map (hf : Read f) {u : α → β} (hu : Primrec u) :
    Read (fun k z => u (f k z)) := by
  obtain ⟨e, he, h⟩ := hf
  refine ⟨_, (Primrec.option_map₁ hu).comp he, fun k z => ?_⟩
  obtain ⟨b, hb⟩ := h k z
  exact ⟨b, fun m => by rw [hb]; split <;> rfl⟩

def pair (hf : Read f) (hg : Read g) : Read (fun k z => (f k z, g k z)) := by
  obtain ⟨e, he, h⟩ := hf
  obtain ⟨d, hd, j⟩ := hg
  refine ⟨fun p => (e p).bind fun a => (d p).map (fun b => (a, b)),
    he.option_bind ((hd.comp Primrec.fst).option_map
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂, fun k z => ?_⟩
  obtain ⟨b, hb⟩ := h k z
  obtain ⟨c, hc⟩ := j k z
  refine ⟨max b c, fun m => ?_⟩
  by_cases u : b ≤ m <;> by_cases v : c ≤ m <;> simp [hb, hc, u, v]

def map₂ (hf : Read f) (hg : Read g) {u : α → β → γ} (hu : Primrec₂ u) :
    Read (fun k z => u (f k z) (g k z)) :=
  (hf.pair hg).map (Primrec₂.uncurry.mpr hu)

def lookup {i : ℕ → (ℕ → ℕ) → ℕ} (hi : Read i) :
    Read (fun k z => z (i k z)) := by
  obtain ⟨e, he, h⟩ := hi
  refine ⟨fun p => (e p).bind (fun a => p.2[a]?),
    he.option_bind (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂,
    fun k z => ?_⟩
  obtain ⟨b, hb⟩ := h k z
  refine ⟨max b (i k z + 1), fun m => ?_⟩
  simp only [hb, max_le_iff]
  by_cases u : b ≤ m
  · by_cases v : i k z < m
    · simp [u, Nat.succ_le_iff, v, cut]
    · have w : (cut z m)[i k z]? = none := List.getElem?_eq_none (by simp [cut, le_of_not_gt v])
      simp [u, Nat.succ_le_iff, v, w]
  · simp [u]

end Read

structure Test (P : ℕ → (ℕ → ℕ) → Prop) where
  f : ℕ → (ℕ → ℕ) → Bool
  read : Read f
  spec : ∀ k z, f k z = true ↔ P k z

namespace Test

variable {P Q : ℕ → (ℕ → ℕ) → Prop}

def rel {f : ℕ → (ℕ → ℕ) → α} {g : ℕ → (ℕ → ℕ) → β}
    (hf : Read f) (hg : Read g) {R : α → β → Prop} [DecidableRel R] (h : PrimrecRel R) :
    Test (fun k z => R (f k z) (g k z)) := by
  exact ⟨_, hf.map₂ hg h.decide, fun _ _ => decide_eq_true_iff⟩

def eq [DecidableEq α] {f g : ℕ → (ℕ → ℕ) → α} (hf : Read f) (hg : Read g) :
    Test (fun k z => f k z = g k z) := rel hf hg Primrec.eq

def le {f g : ℕ → (ℕ → ℕ) → ℕ} (hf : Read f) (hg : Read g) :
    Test (fun k z => f k z ≤ g k z) := rel hf hg Primrec.nat_le

def not (hp : Test P) : Test (fun k z => ¬ P k z) := by
  obtain ⟨f, hf, h⟩ := hp
  exact ⟨_, hf.map Primrec.not, fun k z => by simp [← h]⟩

def and (hp : Test P) (hq : Test Q) : Test (fun k z => P k z ∧ Q k z) := by
  obtain ⟨f, hf, h⟩ := hp
  obtain ⟨g, hg, j⟩ := hq
  exact ⟨_, hf.map₂ hg Primrec.and, fun k z => by simp [h, j]⟩

def or (hp : Test P) (hq : Test Q) : Test (fun k z => P k z ∨ Q k z) := by
  obtain ⟨f, hf, h⟩ := hp
  obtain ⟨g, hg, j⟩ := hq
  exact ⟨_, hf.map₂ hg Primrec.or, fun k z => by simp [h, j]⟩

def imp (hp : Test P) (hq : Test Q) : Test (fun k z => P k z → Q k z) := by
  simpa only [imp_iff_not_or] using hp.not.or hq

def iff (hp : Test P) (hq : Test Q) : Test (fun k z => P k z ↔ Q k z) := by
  simpa only [iff_iff_implies_and_implies] using (hp.imp hq).and (hq.imp hp)

def ok (hp : Test P) (a : List ℕ) :=
  ∀ k ∈ List.range a.length, hp.read.eval (k, a) ≠ some false

instance (hp : Test P) (a : List ℕ) : Decidable (hp.ok a) := by unfold ok; infer_instance

def check (hp : Test P) (a : List ℕ) := decide (hp.ok a)

theorem pr (hp : Test P) : Primrec hp.check := by
  have r : PrimrecRel (fun k a => ¬ hp.read.eval (k, a) = some false) :=
    (Primrec.eq.comp hp.read.pr (Primrec.const (some false))).not
  have h : PrimrecPred hp.ok :=
    r.forall_mem_list.comp (Primrec.list_range.comp Primrec.list_length) Primrec.id
  exact h.decide

theorem correct (hp : Test P) (z : ℕ → ℕ) :
    (∀ k, P k z) ↔ ∀ m, hp.check (cut z m) = true := by
  simp only [check, decide_eq_true_iff, ok]
  constructor
  · intro hall m k _
    obtain ⟨b, hb⟩ := hp.read.bound k z
    rw [hb, (hp.spec k z).mpr (hall k)]
    split <;> simp
  · intro hall k
    obtain ⟨b, hb⟩ := hp.read.bound k z
    apply (hp.spec k z).mp
    have hlt : k < (cut z (max b (k+1))).length := by simp [cut]
    simpa [hb, le_max_left] using hall _ k (List.mem_range.mpr hlt)

end Test

end Prefix

section Tests

abbrev N := ℕ → Y → ℕ
abbrev O := ℕ → Y → Y
def Oracle (y : O) := ∀ {i : N}, Read i → Read (fun k z => y k z (i k z))

variable {a b i g n : N} {y w : O}

def Read.p (ha : Read a) (hb : Read b) : Read (fun k z => Nat.pair (a k z) (b k z)) :=
  ha.map₂ hb Primrec₂.natPair

def Read.l (ha : Read a) : Read (fun k z => (a k z).unpair.1) :=
  (ha.map Primrec.unpair).map Primrec.fst

def Read.r (ha : Read a) : Read (fun k z => (a k z).unpair.2) :=
  (ha.map Primrec.unpair).map Primrec.snd

def Oracle.col (h : Oracle w) (j : ℕ) : Oracle (fun k z => lane (w k z) j) :=
  fun hi => h ((Read.const j).p hi)

def Oracle.bit (h : Oracle w) (hg : Read g) (ha : Read a) :
    Read (fun k z => val (w k z) (g k z) (a k z)) :=
  (h.col 2 (hg.p ha)).map₂ (Read.const 1) Primrec.beq

def rule_test (hy : Oracle y) (hw : Oracle w) (hg : Read g) (ha : Read a) (hi : Read i) :
    Test (fun k z => Rule (lane (w k z) 0 (a k z)) (y k z)
      (fun j => val (w k z) (g k z) (child (a k z) j)) (i k z)) := by
  have d := hw.col 0 ha
  have u := d.map₂ (Read.const 3) Primrec.nat_sub
  have f := hw.bit hg (ha.map₂ (Read.const 0) child_pr)
  have v := hw.bit hg (ha.map₂ hi child_pr)
  exact ((Test.eq d (Read.const 1)).and (Test.eq f (Read.const true)).not).or
    (((Test.eq d (Read.const 2)).and (Test.eq v (Read.const true))).or
    ((Test.le (Read.const 3) d).and (Test.eq (hy u.l) u.r)))

def check_test {I : ℕ → Y → ℕ → Y} (hn : Read n) (hw : Oracle w)
    (hg : Read g) (ha : Read a) (hi : Read i) (hy : Oracle (fun k z => I k z (g k z))) :
    Test (fun k z => Check (n k z) (I k z) (w k z) (g k z) (a k z) (i k z)) := by
  have d := hw.col 0 ha
  have c := Read.const 0
  have code := (hn.pair (ha.pair (hw.col 1 ha))).map run_pr
  have edge := ((Test.eq d (Read.const 1)).and (Test.eq hi c)).or (Test.eq d (Read.const 2))
  have v := Test.eq (hw.bit hg ha) (Read.const true)
  exact (Test.eq code (d.map Primrec.option_some)).and <|
    (Test.eq (hw.col 0 c) c).not.and <|
    ((Test.eq (hw.col 0 (ha.map₂ hi child_pr)) c).not.iff edge).and <|
    (v.imp (rule_test hy hw hg ha (hw.col 3 (hg.p ha)))).and <|
    (rule_test hy hw hg ha hi).imp v

def hit_test (hw : Oracle w) (ha : Read a) (hb : Read b) (hi : Read i) :
    Test (fun k z => Hit (w k z) (a k z) (b k z) (i k z)) :=
  Test.eq (hw.bit ((ha.p hb).p hi) (Read.const 0)) (Read.const true)

def graph_test (hw : Oracle w) (ha : Read a) (hb : Read b) (hi : Read i) (hg : Read g) :
    Test (fun k z => CellOK (w k z) (a k z) (b k z) (i k z) (g k z)) := by
  have h := hit_test hw ha hb hi
  exact ((hit_test hw ha hb (Read.const 0)).or
    ((hit_test hw ha hb (Read.const 1)).or (hit_test hw ha hb (Read.const 2)))).and <|
    (h.imp (Test.le hi (Read.const 2))).and <|
    h.imp ((hit_test hw ha hb hg).imp (Test.eq hi hg))

def pass_test (hy : Oracle y) (hw : Oracle w) (ha : Read a) (hb : Read b) :
    Test (fun k z => Pass (y k z) (w k z) (a k z) (b k z)) := by
  have s := Read.const 1
  exact (Test.le (hw.col 4 (Read.const 0)) ha).imp <|
    (Test.le (hw.col 4 (ha.map₂ s Primrec.nat_add)) hb).imp <|
    (hit_test hw ha hb (Read.const 0)).or <|
    hit_test hw ha hb ((hy (ha.p hb)).map₂ s Primrec.nat_add)

end Tests

section Result

/- The oracle combines the numerical parameter, real input and one Baire witness. -/
def tape (p : ℕ) (x z : Y) : Y := join fun
  | 0 => fun _ => p
  | 1 => x
  | _ => z

def number (u : Y) := lane u 0 0

def inputs : Oracle (fun _ z => z) := fun h => h.lookup

def number_read : Read (fun _ z => number z) := inputs.col 0 (Read.const 0)

def ForFour (P : Y → ℕ → ℕ → ℕ → ℕ → Prop) (k : ℕ) (z : Y) :=
  P z k.unpair.1.unpair.1 k.unpair.1.unpair.2 k.unpair.2.unpair.1 k.unpair.2.unpair.2

theorem four {P : Y → ℕ → ℕ → ℕ → ℕ → Prop} (h : Test (ForFour P)) :
    ∀ z, (∀ a b i j, P z a b i j) ↔ ∀ m, h.check (cut z m) = true := by
  refine fun z => (Iff.intro (fun f k => f _ _ _ _) ?_).trans (h.correct z)
  intro f a b i j
  simpa [ForFour] using f (pair (pair a b) (pair i j))

def RootCheck (u : Y) (g a i _j : ℕ) :=
  Check (number u).unpair.1 (fun _ => lane u 1) (lane u 2) g a i ∧
  val (lane u 2) 0 0 = ((number u).unpair.2 == 1)

def root_test : Test (ForFour RootCheck) := by
  have h := Read.var
  exact (check_test (I := fun _ z _ => lane z 1) number_read.l (inputs.col 2)
    h.l.l h.l.r h.r.l (inputs.col 1)).and <|
    Test.eq (Oracle.bit (inputs.col 2) (Read.const 0) (Read.const 0))
      (number_read.r.map₂ (Read.const 1) Primrec.beq)

def rootCheck := root_test.check
theorem root_pr : Primrec rootCheck := root_test.pr

theorem root_prefix (n : ℕ) (y : Y) (b : Bool) (z : Y) : Witness n y b z ↔
    ∀ m, rootCheck (cut (tape (pair n b.toNat) y z) m) = true := by
  rw [rootCheck, ← four root_test]
  simp only [RootCheck, number, tape, lane_join, Nat.unpair_pair]
  have hb : (b.toNat == 1) = b := by cases b <;> rfl
  rw [hb]
  exact ⟨fun h g a i _ => ⟨h.1 g a i, h.2⟩,
    fun h => ⟨fun g a i => (h g a i 0).1, (h 0 0 0 0).2⟩⟩

theorem root_analytic {n : ℕ} (h : Valid n) (y : Y) (b : Bool) :
    (Holds n y ↔ b = true) ↔
      ∃ z, ∀ m, rootCheck (cut (tape (pair n b.toNat) y z) m) = true :=
  (polarities h y b).trans (exists_congr (root_prefix n y b))

def AllCheck (u : Y) (r k s t : ℕ) :=
  Check (number u) probe (lane u 2) r k s ∧
  CellOK (lane u 2) r k s t ∧ Pass (lane u 1) (lane u 2) r k

def all_test : Test (ForFour AllCheck) := by
  have h := Read.var
  have w : Oracle (fun _ z => lane z 2) := inputs.col 2
  exact (check_test (I := fun _ _ => probe) number_read w h.l.l h.l.r h.r.l
    (fun _ => h.l.l)).and <|
    (graph_test w h.l.l h.l.r h.r.l h.r.r).and (pass_test (inputs.col 1) w h.l.l h.l.r)

def acceptCheck := all_test.check
theorem accept_pr : Primrec acceptCheck := all_test.pr

theorem accept_prefix (n : ℕ) (u z : Y) : Accept n u z ↔
    ∀ m, acceptCheck (cut (tape n u z) m) = true := by
  rw [acceptCheck, ← four all_test]
  simp only [AllCheck, number, tape, lane_join]
  exact ⟨fun h r k s t => ⟨h.1 r k s, h.2.1 r k s t, h.2.2 r k⟩,
    fun h => ⟨fun r k s => (h r k s 0).1, fun r k s t => (h r k s t).2.1,
      fun r k => (h r k 0 0).2.2⟩⟩

theorem U_lightface (n : ℕ) (x : W) :
    (¬ U n x ↔ ∃ z, ∀ m, acceptCheck (cut (tape n (flat x) z) m) = true) ∧
    (U n x ↔ ∀ z, ∃ m, acceptCheck (cut (tape n (flat x) z) m) = false) := by
  constructor
  · simp only [U, ← not_exists, not_not, ← accept_prefix]
  · simp only [U, accept_prefix, not_forall, Bool.not_eq_true]

end Result

section Validity

def Challenge (n a i : ℕ) (l t f j : Y) (b k : ℕ) :=
  run n a b ≠ none ∧ (run n k (t k) = some (l k) →
    (l 0 ≠ 0 ∧ (l (child a i) ≠ 0 ↔ Branch (l a) i)) ∧
    ¬ (f (k+1) = child (f k) (j k) ∧ l (f (k+1)) ≠ 0))

theorem challenge_iff (n : ℕ) :
    Valid n ↔ ∀ a i l t f j, ∃ b k, Challenge n a i l t f j b k := by
  rw [valid_test]
  constructor
  · rintro ⟨hr, hu⟩ a i l t f j
    obtain ⟨d, b, hb⟩ := hr a
    refine ⟨b, ?_⟩
    have hd := Option.ne_none_iff_exists'.mpr ⟨d, hb⟩
    by_cases ht : ∀ k, run n k (t k) = some (l k)
    · obtain ⟨hs, hp⟩ := hu l (fun k => ⟨t k, ht k⟩)
      have h : ¬ ∀ k : ℕ, f (k+1) = child (f k) (j k) ∧ l (f (k+1)) ≠ 0 :=
        fun he => hp ⟨f, fun k => ⟨j k, he k⟩⟩
      obtain ⟨k, hk⟩ := not_forall.mp h
      exact ⟨k, hd, fun _ => ⟨⟨hs.1, hs.2 a i⟩, hk⟩⟩
    obtain ⟨k, hk⟩ := not_forall.mp ht
    exact ⟨k, hd, fun he => (hk he).elim⟩
  · intro h
    constructor
    · intro a
      obtain ⟨b, _, hb, _⟩ := h a 0 id id id id
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hb
      exact ⟨d, b, hd⟩
    intro l hl
    choose t ht using hl
    have hs : ∀ a i, l 0 ≠ 0 ∧ (l (child a i) ≠ 0 ↔ Branch (l a) i) := by
      intro a i
      obtain ⟨_, k, _, hk⟩ := h a i l t id id
      exact (hk (ht k)).1
    refine ⟨⟨(hs 0 0).1, fun a i => (hs a i).2⟩, ?_⟩
    rintro ⟨f, hf⟩
    choose j hj using hf
    obtain ⟨_, k, _, hk⟩ := h 0 0 l t f j
    exact (hk (ht k)).2 (hj k)

def adverse (p : ℕ) (u : Y) :=
  let z := lane u 2
  ¬ Challenge (number u) (lane z 0 0) (lane z 0 1) (lane z 1) (lane z 2)
    (lane z 3) (lane z 4) p.unpair.1 p.unpair.2

def invalid_test : Test adverse := by
  have w : Oracle (fun _ z => lane z 2) := inputs.col 2
  have c := Read.const 0
  have e := Read.const 1
  have a := w.col 0 c
  have i := w.col 0 e
  have d := w.col 1 a
  have k := Read.var.r
  have x := w.col 3 (k.map₂ e Primrec.nat_add)
  have y := (w.col 3 k).map₂ (w.col 4 k) child_pr
  have step := (Test.eq x y).and (Test.eq (w.col 1 x) c).not
  have edge := ((Test.eq d e).and (Test.eq i c)).or (Test.eq d (Read.const 2))
  have tree := (Test.eq (w.col 1 c) c).not.and
    ((Test.eq (w.col 1 (a.map₂ i child_pr)) c).not.iff edge)
  have code := (number_read.pair (k.pair (w.col 2 k))).map run_pr
  have halt := (number_read.pair (a.pair Read.var.l)).map run_pr
  exact ((Test.eq halt (Read.const none)).not.and
    ((Test.eq code ((w.col 1 k).map Primrec.option_some)).imp (tree.and step.not))).not

def invalidCheck := invalid_test.check
theorem invalid_pr : Primrec invalidCheck := invalid_test.pr

theorem valid_lightface (n : ℕ) :
    Valid n ↔ ∀ z, ∃ m, invalidCheck (cut (tape n id z) m) = false := by
  have h (z : Y) : (∃ m, invalidCheck (cut (tape n id z) m) = false) ↔
      ∃ b k, Challenge n (lane z 0 0) (lane z 0 1) (lane z 1) (lane z 2)
        (lane z 3) (lane z 4) b k := by
    have e := not_congr (invalid_test.correct (tape n id z))
    simp only [adverse, number, tape, lane_join, not_forall, not_not, Bool.not_eq_true] at e
    refine e.symm.trans ⟨?_, ?_⟩
    · rintro ⟨p, hp⟩
      exact ⟨_, _, hp⟩
    · rintro ⟨b, k, hp⟩
      exact ⟨Nat.pair b k, by simpa only [Nat.unpair_pair] using hp⟩
  rw [challenge_iff, forall_congr' h]
  refine ⟨fun H _ => H _ _ _ _ _ _, fun H a i l t f j => ?_⟩
  let s : ℕ → Y
    | 0 => fun b => if b = 0 then a else i
    | 1 => l
    | 2 => t
    | 3 => f
    | _ => j
  simpa [s] using H (join s)

end Validity

end InvariantsUniversality.Effective.KW922Eval
