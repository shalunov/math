import LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.BorelDeterminacy

/-!
# Borel Wadge comparison for Baire space and a pair of Cantor tapes

The game is on the full natural-number tree. A branch is read on even and odd
turns starting at zero. The winning set specified to LeanPool belongs to I.
-/
namespace InvariantsUniversality.BorelWadge
open Filter Topology Set Descriptive Tree GaleStewartGame MeasureTheory
open scoped Stream'.Discrete
noncomputable section

abbrev Tape := ℕ → ℕ
abbrev Square := (ℕ → Bool) × (ℕ → Bool)

/-- The source and the raw replies use disjoint coordinates of a single branch. -/
def source (r : Tape) (i : ℕ) := r (2 * i)
def reply (r : Tape) (i : ℕ) := r (2 * i + 1)

theorem source_continuous : Continuous source :=
  continuous_pi fun i => continuous_apply (2 * i)

theorem reply_continuous (i : ℕ) : Continuous (fun r => reply r i) :=
  continuous_apply (2 * i + 1)

def encode : Bool × Bool → ℕ
  | (false, false) => 1
  | (false, true) => 2
  | (true, false) => 3
  | (true, true) => 4

def bits : ℕ → Bool × Bool
  | 1 => (false, false)
  | 2 => (false, true)
  | 3 => (true, false)
  | _ => (true, true)

theorem encode_spec (p : Bool × Bool) :
    encode p ≠ 0 ∧ encode p ≤ 4 ∧ bits (encode p) = p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide

/-- A zero adds nothing. A separate test rejects every malformed reply. -/
def buffer (r : Tape) : ℕ → List ℕ
  | 0 => []
  | t + 1 => buffer r t ++ if reply r t = 0 then [] else [reply r t]

theorem buffer_prefix (r : Tape) {t u : ℕ} (h : t ≤ u) : buffer r t <+: buffer r u := by
  induction u, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ u _ ih => rw [buffer]; exact ih.trans (List.prefix_append _ _)

theorem eventually_same {X : Type*} [TopologicalSpace X] {f : X → ℕ}
    (hf : Continuous f) (x : X) : ∀ᶠ y in 𝓝 x, f y = f x :=
  hf.continuousAt.preimage_mem_nhds (isOpen_discrete {f x} |>.mem_nhds rfl)

/-- Each finite transcript is locally constant, with no legality hypothesis. -/
theorem buffer_local (r : Tape) (t : ℕ) :
    ∀ᶠ s in 𝓝 r, buffer s t = buffer r t := by
  induction t with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ t ih =>
    filter_upwards [ih, eventually_same (reply_continuous t) r] with s hs he
    simp only [buffer, hs, he]

/-- The second conjunct requires unboundedly many emissions. Thus stalling
forever, even after a nonempty finite output, loses for II. -/
def legal : Set Tape :=
  {r | ∀ t, reply r t ≤ 4} ∩ {r | ∀ n, ∃ t, n < (buffer r t).length}

theorem legal_measurable : MeasurableSet legal := by
  unfold legal
  apply MeasurableSet.inter
  · rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro t
    apply IsOpen.measurableSet
    exact (isOpen_discrete {k : ℕ | k ≤ 4}).preimage (reply_continuous t)
  · rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro n
    rw [ofPred_exists]
    apply MeasurableSet.iUnion
    intro t
    apply IsOpen.measurableSet
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    filter_upwards [buffer_local r t] with s hs
    rw [hs]
    exact hr

/-- A read takes place on the actual legal domain. Any long enough buffer
gives the same symbol. -/
def symbol (z : legal) (n : ℕ) : ℕ :=
  (buffer z.val (z.property.2 n).choose)[n]'(z.property.2 n).choose_spec

theorem read_at (z : legal) (n t : ℕ) (h : n < (buffer z.val t).length) :
    symbol z n = (buffer z.val t)[n] := by
  unfold symbol
  rcases le_total (z.property.2 n).choose t with hle | hle
  · exact (buffer_prefix _ hle).getElem (z.property.2 n).choose_spec
  · exact ((buffer_prefix _ hle).getElem h).symm

theorem symbol_continuous (n : ℕ) : Continuous (fun z => symbol z n) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨t,ht⟩ := z.property.2 n
  apply (continuousAt_const (y := symbol z n)).congr
  have h : ∀ᶠ w : legal in 𝓝 z, buffer w.val t = buffer z.val t :=
    (continuous_subtype_val.tendsto z).eventually (buffer_local z.val t)
  filter_upwards [h] with w hw
  rw [read_at z n t ht, read_at w n t (by rw [hw]; exact ht)]
  exact List.getElem_of_eq hw.symm ht

def output (z : legal) : Square :=
  (fun n => (bits (symbol z n)).1, fun n => (bits (symbol z n)).2)

theorem output_continuous : Continuous output := by
  have hb : Continuous bits := continuous_of_discreteTopology
  exact (continuous_pi fun n => (hb.comp (symbol_continuous n)).fst).prodMk
    (continuous_pi fun n => (hb.comp (symbol_continuous n)).snd)

/-- To test a strategy for I we supply both bits at every odd turn. -/
def send (y : Square) (i : ℕ) := encode (y.1 i, y.2 i)

theorem send_continuous : Continuous send := by
  have he : Continuous encode := continuous_of_discreteTopology
  exact continuous_pi fun i => he.comp (((continuous_apply i).comp continuous_fst).prodMk
    ((continuous_apply i).comp continuous_snd))

theorem unskipped {r : Tape} {y : Square} (h : reply r = send y) :
    ∃ hr : r ∈ legal, output ⟨r,hr⟩ = y := by
  have hs (i : ℕ) : reply r i ≠ 0 ∧ reply r i ≤ 4 ∧ bits (reply r i) = (y.1 i, y.2 i) := by
    rw [h]
    exact encode_spec _
  have hb (t : ℕ) : buffer r (t+1) = buffer r t ++ [reply r t] := by
    rw [buffer, ite_eq_right (hs t).1]
  have hl (t : ℕ) : (buffer r t).length = t := by
    induction t with
    | zero => rfl
    | succ t ih => simp [hb, ih]
  have hr : r ∈ legal :=
    ⟨fun i => (hs i).2.1, fun n => ⟨n+1, by rw [hl]; exact Nat.lt_succ_self n⟩⟩
  have hr' (n : ℕ) : symbol ⟨r,hr⟩ n = reply r n := by
    have ht : n < (buffer r (n+1)).length := by rw [hl]; exact Nat.lt_succ_self n
    rw [read_at ⟨r,hr⟩ n (n+1) ht]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem ht, hb, List.getElem?_append_right (hl n).le, hl]
    simp
  refine ⟨hr, Prod.ext (funext fun n => ?_) (funext fun n => ?_)⟩ <;>
    simp only [output, hr', (hs n).2.2]

/-- II wins precisely on legal branches satisfying the membership biconditional. -/
def winII (A : Set Tape) (G : Set Square) : Set Tape :=
  Subtype.val '' {z : legal | source z.val ∈ A ↔ output z ∈ G}

theorem winII_iff {A : Set Tape} {G : Set Square} {r : Tape} :
    r ∈ winII A G ↔ ∃ hr : r ∈ legal, (source r ∈ A ↔ output ⟨r,hr⟩ ∈ G) := by
  constructor
  · rintro ⟨⟨_,hr⟩,h,rfl⟩
    exact ⟨hr,h⟩
  · rintro ⟨hr,h⟩
    exact ⟨⟨r,hr⟩,h,rfl⟩

theorem winII_measurable {A : Set Tape} {G : Set Square}
    (hA : MeasurableSet A) (hG : MeasurableSet G) : MeasurableSet (winII A G) := by
  apply (MeasurableEmbedding.subtype_coe legal_measurable).measurableSet_image'
  apply MeasurableSet.iff
  · exact hA.preimage (source_continuous.comp continuous_subtype_val).measurable
  · exact hG.preimage output_continuous.measurable

abbrev full := (⊤ : tree ℕ)

def raw (b : body full) : Tape := b.val

/-- The native stream topology is a product of discrete spaces. -/
theorem raw_continuous : Continuous raw := continuous_subtype_val

def game (A : Set Tape) (G : Set Square) : Game ℕ :=
  ⟨full, raw ⁻¹' (winII A G)ᶜ⟩

theorem payoff_borel {A : Set Tape} {G : Set Square}
    (hA : MeasurableSet A) (hG : MeasurableSet G) :
    MeasurableSet[borel _] (game A G).payoff := by
  have h : MeasurableSet[borel Tape] (winII A G)ᶜ := by
    rw [← BorelSpace.measurable_eq]
    exact (winII_measurable hA hG).compl
  exact h.preimage raw_continuous.borel_measurable

section Play
variable {p : Player} (s : Strategy full p)

/-- At a turn of the opponent, read exactly the corresponding external move.
On the strategy's own turns use its native extension of the history. -/
def move (l : List ℕ) (a : ℕ) : ℕ :=
  if hp : l.length % 2 = p.toNat then
    (s ⟨l, CompleteSublattice.mem_top⟩ hp).val
  else a

def history (x : Tape) : ℕ → List ℕ
  | 0 => []
  | k + 1 => history x k ++ [move s (history x k) (x (k / 2))]

def play (x : Tape) (k : ℕ) := move s (history s x k) (x (k / 2))

theorem history_length (x : Tape) (k : ℕ) : (history s x k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [history, ih]

theorem history_local (x : Tape) (k : ℕ) :
    ∀ᶠ y in 𝓝 x, history s y k = history s x k := by
  induction k with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ k ih =>
    filter_upwards [ih, eventually_same (continuous_apply (k / 2)) x] with y hy he
    simp only [history, hy, he]

theorem play_continuous : Continuous (play s) := by
  apply continuous_pi
  intro k
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (continuousAt_const (y := play s x k)).congr
  filter_upwards [history_local s x k, eventually_same (continuous_apply (k / 2)) x] with y hy he
  simp only [play, hy, he]

theorem external_move (x : Tape) (k : ℕ) (h : k % 2 ≠ p.toNat) :
    play s x k = x (k / 2) := by
  unfold play move
  exact dite_eq_right (by rw [history_length]; exact h)

theorem history_compatible (x : Tape) (k : ℕ) : history s x k ∈ s.pre.subtree := by
  induction k with
  | zero => exact (s.pre.subtree_ne).mpr CompleteSublattice.mem_top
  | succ k ih =>
    let v : s.pre.subtree := ⟨_,ih⟩
    rw [history]
    by_cases hp : IsPosition (history s x k) p
    · apply (s.pre.subtree_compatible_iff v hp).mpr
      refine ⟨CompleteSublattice.mem_top, ?_⟩
      apply Tree.ExtensionsAt.ext
      exact dite_eq_left hp
    · have ho : IsPosition (history s x k) p.swap := by
        unfold IsPosition at *
        cases p <;> simp at * <;> omega
      exact (s.pre.subtree_fair v ho).mpr CompleteSublattice.mem_top

def stream (x : Tape) : Stream' ℕ := play s x

theorem compatible (x : Tape) : stream s x ∈ body s.pre.subtree := by
  apply mem_body_of_take 0
  intro k hk
  clear hk
  have ht : Stream'.take k (stream s x) = history s x k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Stream'.take_succ', ih]; rfl
  rw [ht]
  exact history_compatible s x k

end Play

theorem play_zero (s : Strategy full .zero) (x : Tape) : reply (play s x) = x := by
  funext i
  unfold reply
  rw [external_move s x _ (by simp), show (2*i+1)/2 = i by omega]

theorem play_one (s : Strategy full .one) (x : Tape) : source (play s x) = x := by
  funext i
  unfold source
  rw [external_move s x _ (by simp), show (2*i)/2 = i by omega]

variable {A : Set Tape} {G : Set Square}

/-- Player zero wins the complement of II's success set. Supplying a
non-skipping opponent rules out both kinds of illegality. -/
theorem from_zero (s : Strategy full .zero)
    (hw : s.pre.IsWinning (G := game A G)) :
    ∃ g : Square → Tape, Continuous g ∧ Gᶜ = g ⁻¹' A := by
  refine ⟨source ∘ play s ∘ send,
    source_continuous.comp ((play_continuous s).comp send_continuous), ?_⟩
  ext y
  obtain ⟨b,hb,he⟩ := hw (compatible s (send y))
  change raw b ∉ winII A G at hb
  have he' : raw b = play s (send y) := he
  rw [he'] at hb
  obtain ⟨hr,hy⟩ := unskipped (play_zero s (send y))
  have hn : ¬ (source (play s (send y)) ∈ A ↔ y ∈ G) := by
    intro h
    apply hb
    exact winII_iff.mpr ⟨hr, by rw [hy]; exact h⟩
  change y ∉ G ↔ source (play s (send y)) ∈ A
  tauto

/-- Against every source the winning strategy for player one must emit
infinitely many genuine symbols. Thus the entire play map lifts to `legal`. -/
theorem from_one (s : Strategy full .one)
    (hw : s.pre.IsWinning (G := game A G)) :
    ∃ f : Tape → Square, Continuous f ∧ A = f ⁻¹' G := by
  have h (x : Tape) : play s x ∈ winII A G := by
    obtain ⟨b,hb,he⟩ := hw (compatible s x)
    change ¬ raw b ∉ winII A G at hb
    have he' : raw b = play s x := he
    rw [← he']
    exact not_not.mp hb
  have hl (x : Tape) := (winII_iff.mp (h x)).choose_spec
  let lift : Tape → legal := fun x => ⟨play s x, (winII_iff.mp (h x)).choose⟩
  have hc : Continuous lift := (play_continuous s).subtype_mk _
  refine ⟨output ∘ lift, output_continuous.comp hc, ?_⟩
  ext x
  have hx : source (play s x) ∈ A ↔ output (lift x) ∈ G := hl x
  rw [play_one] at hx
  exact hx

/-- The ordinary Borel Wadge comparison with the graph viewed as a set of
pairs. Both measurable spaces are the original countable product spaces. -/
theorem comparison {A : Set (ℕ → ℕ)} {G : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hA : MeasurableSet A) (hG : MeasurableSet G) :
    (∃ f, Continuous f ∧ A = f ⁻¹' G) ∨
    (∃ g, Continuous g ∧ Gᶜ = g ⁻¹' A) := by
  obtain ⟨p,s,hw⟩ := borel_determinacy (G := game A G) (payoff_borel hA hG) top_isPruned
  cases p with
  | zero => exact Or.inr (from_zero s hw)
  | one => exact Or.inl (from_one s hw)

end
end InvariantsUniversality.BorelWadge
