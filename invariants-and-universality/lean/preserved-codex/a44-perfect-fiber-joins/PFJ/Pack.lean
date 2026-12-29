import PFJ.EdgeLaw

/-!
# A fair tape for the observed part of a sequence of edges

Each incomplete edge contributes the three bits per observed share, while
a complete edge contributes its free triples and two bits for its total.
We flatten the resulting finite blocks in order, using a running offset.
The encoder never reads a secret. The decoder only uses the secret at
fully visible edges. The offset construction permits masks and secrets
to vary continuously on the domain with infinitely many visible edges.
-/

open MeasureTheory PFJ.Cyclic Set Filter
open scoped Topology

namespace PFJ.Pack
noncomputable section

abbrev Mask (k : ℕ) := ℕ → Fin k → Bool
abbrev Field (k : ℕ) := ℕ → Fin k → G
abbrev Tape := ℕ → Bool
abbrev Sample (k : ℕ) (β : Tape) := ∀ e, Legal (Fin k) (β e) 0

def law (k : ℕ) (β : Tape) := Measure.infinitePi fun e ↦ fair (Legal (Fin k) (β e) 0)

instance law_prob (k : ℕ) [NeZero k] (β : Tape) : IsProbabilityMeasure (law k β) := by
  unfold law
  infer_instance

variable {k : ℕ}

def shown (p : Fin k → Bool) (x : Fin k → G) : Fin k → G :=
  fun i ↦ if p i then x i else 0

def observe (m : Mask k) {β : Tape} (ω : Sample k β) : Field k :=
  fun e ↦ shown (m e) (ω e).1

def Active (m : Mask k) := ∀ n : ℕ, ∃ e ≥ n, ∃ i, m e i = true

/-- A one-edge coding including both inverses and the actual distribution
of the bits. The number of positions depends on the viewing mask alone. -/
structure Codec (p : Fin k → Bool) where
  Pos : Type
  [finite : Fintype Pos]
  active : (∃ i, p i = true) → Nonempty Pos
  enc : (Fin k → G) → Pos → Bool
  dec : Bool → (Pos → Bool) → Fin k → G
  left : ∀ (b a : Bool), ((∀ i, p i = true) → a = b) →
    ∀ x : Legal (Fin k) b 0, dec a (enc (shown p x.1)) = shown p x.1
  right : ∀ b r, enc (dec b r) = r
  fairBits : ∀ b, MeasurePreserving (fun x : Legal (Fin k) b 0 ↦ enc (shown p x.1))
    (fair _) (Martin.coinMeasure Pos)

attribute [instance] Codec.finite

def properCodec (p : Fin k → Bool) (j : Fin k) (hj : ¬ p j = true) : Codec p where
  Pos := {i // p i = true} × Fin 3
  active h := by
    obtain ⟨i, hi⟩ := h
    exact ⟨⟨i, hi⟩, 0⟩
  enc x := (Block.triples {i // p i = true}).symm (fun i ↦ x i)
  dec _ r i := if h : p i = true then Block.triples _ r ⟨i, h⟩ else 0
  left := by
    intro b a _ x
    funext i
    by_cases hi : p i = true <;> simp [hi, shown]
  right := by
    intro b r
    apply (Block.triples _).injective
    rw [Equiv.apply_symm_apply]
    funext i
    simp [i.2]
  fairBits := by
    intro b
    have he (x : Legal (Fin k) b 0) :
        (fun i : {i // p i = true} ↦ shown p x.1 i) = (fun i : {i // p i = true} ↦ x.1 i) :=
      funext fun i ↦ by simp [shown, i.2]
    simp_rw [he]
    exact (Readout.proper (fun i ↦ p i = true) j hj b 0).law

def fullEnc (j : Fin k) (x : Fin k → G) : BitPositions j → Bool :=
  encodeBits j (secret (0 + total x)) 0 ⟨x, rfl⟩

lemma fullEnc_eq (j : Fin k) {b : Bool} (x : Legal (Fin k) b 0) :
    fullEnc j x.1 = encodeBits j b 0 x := rfl

def fullCodec (p : Fin k → Bool) (j : Fin k) (h : ∀ i, p i = true) : Codec p where
  Pos := BitPositions j
  active _ := ⟨Sum.inr 0⟩
  enc := fullEnc j
  dec b r := ((encodeBits j b 0).symm r).1
  left := by
    intro b a hab x
    have he : shown p x.1 = x.1 := funext fun i ↦ by simp [shown, h i]
    rw [he, hab h, fullEnc_eq, Equiv.symm_apply_apply]
  right := by
    intro b r
    rw [fullEnc_eq, Equiv.apply_symm_apply]
  fairBits := by
    intro b
    have he (x : Legal (Fin k) b 0) : shown p x.1 = x.1 :=
      funext fun i ↦ by simp [shown, h i]
    simp_rw [he, fullEnc_eq]
    exact (Readout.full j b 0).law

variable [NeZero k]

def codec (p : Fin k → Bool) : Codec p := by
  by_cases h : ∀ i, p i = true
  · exact fullCodec p 0 h
  · have he := not_forall.mp h
    exact properCodec p he.choose he.choose_spec

abbrev Pos (p : Fin k → Bool) := (codec p).Pos

def width (p : Fin k → Bool) := Fintype.card (Pos p)

def offset (m : Mask k) (e : ℕ) := ∑ i ∈ Finset.range e, width (m i)

def slot (m : Mask k) (e : ℕ) (j : Pos (m e)) :=
  offset m e + (Fintype.equivFin _ j).val

lemma offset_succ (m : Mask k) (e : ℕ) :
    offset m (e+1) = offset m e + width (m e) := Finset.sum_range_succ _ _

lemma offset_mono (m : Mask k) : Monotone (offset m) :=
  monotone_nat_of_le_succ fun i ↦ by rw [offset_succ]; exact Nat.le_add_right _ _

lemma slot_lt (m : Mask k) (e : ℕ) (j : Pos (m e)) : slot m e j < offset m (e+1) := by
  rw [offset_succ]
  exact Nat.add_lt_add_left (Fintype.equivFin _ j).isLt _

lemma offset_le_slot (m : Mask k) (e : ℕ) (j : Pos (m e)) : offset m e ≤ slot m e j :=
  Nat.le_add_right _ _

abbrev Place (m : Mask k) := Σ e, Pos (m e)

def position (m : Mask k) (q : Place m) := slot m q.1 q.2

theorem position_injective (m : Mask k) : Function.Injective (position m) := by
  rintro ⟨e,j⟩ ⟨f,l⟩ h
  change slot m e j = slot m f l at h
  rcases lt_trichotomy e f with hef | rfl | hfe
  · exact ((slot_lt m e j).trans_le
      ((offset_mono m hef).trans (offset_le_slot m f l))).ne h |>.elim
  · unfold slot at h
    have he : j = l := (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))
    rw [he]
  · exact ((slot_lt m f l).trans_le
      ((offset_mono m hfe).trans (offset_le_slot m e j))).ne h.symm |>.elim

lemma offset_unbounded {m : Mask k} (ha : Active m) (n : ℕ) : ∃ e, n ≤ offset m e := by
  induction n with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨f, hf, i, hi⟩ := ha e
    have h := he.trans (offset_mono m hf)
    have hpos : 0 < width (m f) := Fintype.card_pos_iff.mpr ((codec _).active ⟨i, hi⟩)
    exact ⟨f+1, by rw [offset_succ]; omega⟩

lemma position_covers (m : Mask k) {e n : ℕ} (h : n < offset m e) :
    ∃ q, position m q = n := by
  induction e with
  | zero => simp [offset] at h
  | succ e ih =>
    by_cases he : n < offset m e
    · exact ih he
    rw [offset_succ] at h
    let i : Fin (Fintype.card (Pos (m e))) := ⟨n - offset m e, show _ < width (m e) by omega⟩
    refine ⟨⟨e, (Fintype.equivFin _).symm i⟩, ?_⟩
    change offset m e + (Fintype.equivFin _ ((Fintype.equivFin _).symm i)).val = _
    rw [Equiv.apply_symm_apply]
    exact Nat.add_sub_of_le (le_of_not_gt he)

theorem position_surjective {m : Mask k} (ha : Active m) : Function.Surjective (position m) := by
  intro n
  obtain ⟨e, he⟩ := offset_unbounded ha (n+1)
  exact position_covers m (e := e) he

/-- Concatenate all visible blocks, allowing empty blocks. Beyond a finite
sequence of visible bits this definition returns false. -/
def encode (m : Mask k) (x : Field k) (n : ℕ) : Bool := by
  classical
  exact decide (∃ q : Place m, position m q = n ∧ (codec _).enc (x q.1) q.2 = true)

theorem encode_at (m : Mask k) (x : Field k) (q : Place m) :
    encode m x (position m q) = (codec (m q.1)).enc (x q.1) q.2 := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [encode, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, he⟩
    exact position_injective m hp ▸ he
  · exact fun h ↦ ⟨q, rfl, h⟩

def decode (m : Mask k) (β : Tape) (r : Tape) : Field k :=
  fun e ↦ (codec (m e)).dec (β e) (fun j ↦ r (slot m e j))

/-- The secrets may be fictitious where any share is missing. -/
theorem decode_encode (m : Mask k) {β β₀ : Tape}
    (h : ∀ e, (∀ i, m e i = true) → β₀ e = β e) (ω : Sample k β) :
    decode m β₀ (encode m (observe m ω)) = observe m ω := by
  funext e
  have he : (fun j ↦ encode m (observe m ω) (slot m e j)) =
      (codec (m e)).enc ((observe m ω) e) := funext fun j ↦ encode_at _ _ ⟨e,j⟩
  unfold decode
  rw [he]
  exact (codec (m e)).left _ _ (h e) (ω e)

theorem encode_decode (m : Mask k) (β : Tape) (ha : Active m) (r : Tape) :
    encode m (decode m β r) = r := by
  funext n
  obtain ⟨q, rfl⟩ := position_surjective ha n
  rw [encode_at]
  unfold decode
  rw [(codec (m q.1)).right]
  rfl

def readout (m : Mask k) (β : Tape) (e : ℕ) : Readout (fair (Legal (Fin k) (β e) 0)) where
  Bits := Pos (m e)
  encode x := (codec _).enc (shown (m e) x.1)
  law := (codec _).fairBits (β e)

/-- Exact pushforward along the masked observations. -/
theorem encode_law (m : Mask k) (β : Tape) (ha : Active m) :
    MeasurePreserving (fun ω ↦ encode m (observe m ω)) (law k β) Martin.fairCoin := by
  let u := Equiv.ofBijective (position m) ⟨position_injective m, position_surjective ha⟩
  have he : (fun ω : Sample k β ↦ encode m (observe m ω)) =
      fun ω n ↦ Readout.extract (readout m β) ω (u.symm n) := by
    funext ω n
    have hn : position m (u.symm n) = n := u.apply_symm_apply n
    exact (congrArg (encode m (observe m ω)) hn.symm).trans (encode_at _ _ _)
  rw [he]
  exact Readout.oracle_measure (readout m β) u.symm.toEmbedding

/-- All preceding masks determine the offset of a block. -/
lemma continuous_offset (e : ℕ) : Continuous (fun m : Mask k ↦ offset m e) := by
  induction e with
  | zero => simpa [offset] using (continuous_const : Continuous (fun _ : Mask k ↦ (0 : ℕ)))
  | succ e ih =>
    simp_rw [offset_succ]
    exact ih.add ((continuous_of_discreteTopology : Continuous (width (k := k))).comp
      (continuous_apply e))

private lemma stable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] {f : X → Y} (h : Continuous f) (x : X) :
    ∀ᶠ y in 𝓝 x, f y = f x :=
  (h.tendsto x) ((isOpen_discrete ({f x} : Set Y)).mem_nhds rfl)

lemma same_bit {m m' : Mask k} {x x' : Field k} {e : ℕ}
    (hm : m' e = m e) (hs : offset m' e = offset m e) (hx : x' e = x e)
    (j : Pos (m e)) :
    encode m' x' (slot m e j) = encode m x (slot m e j) := by
  have aux (p : Fin k → Bool) (hp : p = m' e) (i : Pos p) :
      encode m' x' (offset m' e + (Fintype.equivFin _ i).val) =
        (codec p).enc (x' e) i := by
    subst p
    exact encode_at _ _ ⟨e, i⟩
  have hh := aux (m e) hm.symm j
  rw [hs, hx] at hh
  exact hh.trans (encode_at m x ⟨e,j⟩).symm

/-- Continuity is joint in the mask and observed field at every point
with infinitely many visible edges. -/
theorem continuousAt_encode (m : Mask k) (x : Field k) (ha : Active m) :
    ContinuousAt (fun p : Mask k × Field k ↦ encode p.1 p.2) (m, x) := by
  refine continuousAt_pi.mpr fun n ↦ ?_
  obtain ⟨⟨e, j⟩, rfl⟩ := position_surjective ha n
  refine (tendsto_pure.mpr ?_).mono_right (pure_le_nhds _)
  filter_upwards [stable ((continuous_apply e).comp continuous_fst) (m, x),
    stable ((continuous_offset e).comp continuous_fst) (m, x),
    stable ((continuous_apply e).comp continuous_snd) (m, x)] with p hm hs hx
  exact same_bit hm hs hx j

/-- The encoder remains measurable even for masks with finite support. -/
theorem measurable_encode :
    Measurable (fun p : Mask k × Field k ↦ encode p.1 p.2) := by
  classical
  refine measurable_pi_iff.mpr fun n ↦ measurable_to_bool ?_
  let U : Type := (Fin k → Bool) × ℕ × (Fin k → G)
  let f (e : ℕ) (p : Mask k × Field k) : U := (p.1 e, offset p.1 e, p.2 e)
  let H : Set U := {q | ∃ j : Pos q.1, q.2.1 + (Fintype.equivFin _ j).val = n ∧
    (codec q.1).enc q.2.2 j = true}
  have he : {p : Mask k × Field k | encode p.1 p.2 n = true} = ⋃ e, f e ⁻¹' H := by
    ext p
    simp only [Set.mem_ofPred_eq, encode, decide_eq_true_eq, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨⟨e,j⟩,hh⟩
      exact ⟨e, j, hh⟩
    · rintro ⟨e,j,hh⟩
      exact ⟨⟨e,j⟩, hh⟩
  change MeasurableSet {p : Mask k × Field k | encode p.1 p.2 n = true}
  rw [he]
  apply MeasurableSet.iUnion
  intro e
  have hc : Continuous (f e) :=
    ((continuous_apply e).comp continuous_fst).prodMk
      (((continuous_offset e).comp continuous_fst).prodMk
        ((continuous_apply e).comp continuous_snd))
  exact ((isOpen_discrete H).preimage hc).measurableSet

private def takeBits (p : Fin k → Bool) (s : ℕ) (r : Tape) (j : Pos p) :=
  r (s + (Fintype.equivFin _ j).val)

private def decodeRow (p : Fin k → Bool) (b : Bool) (s : ℕ) (r : Tape) :=
  (codec p).dec b (takeBits p s r)

/-- Each decoded share uses finitely many preceding masks and finitely
many tape bits. This direction is continuous on the entire product. -/
theorem continuous_decode :
    Continuous (fun p : Mask k × Tape × Tape ↦ decode p.1 p.2.1 p.2.2) := by
  apply continuous_pi
  intro e
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨m, β, r⟩
  have htake : Continuous (takeBits (m e) (offset m e)) :=
    continuous_pi fun j ↦ continuous_apply _
  refine (tendsto_pure.mpr ?_).mono_right (pure_le_nhds _)
  filter_upwards [stable ((continuous_apply e).comp continuous_fst) (m, β, r),
    stable ((continuous_offset e).comp continuous_fst) (m, β, r),
    stable ((continuous_apply e).comp continuous_snd.fst) (m, β, r),
    stable (htake.comp continuous_snd.snd) (m, β, r)] with p hm hs hb hr
  change p.1 e = m e at hm
  change offset p.1 e = offset m e at hs
  change p.2.1 e = β e at hb
  change decodeRow (p.1 e) (p.2.1 e) (offset p.1 e) p.2.2 =
    decodeRow (m e) (β e) (offset m e) r
  rw [hm, hs, hb]
  exact congrArg ((codec (m e)).dec (β e)) hr


omit [NeZero k] in
/-- The mask is allowed to depend measurably on private addresses. -/
theorem measurable_observe (β : Tape) :
    Measurable (fun p : Mask k × Sample k β ↦ observe p.1 p.2) := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  have hp : Measurable (fun p : Mask k × Sample k β ↦ (p.1 e, p.2 e)) := by fun_prop
  exact (measurable_of_countable (fun q : (Fin k → Bool) × Legal (Fin k) (β e) 0 ↦
    shown q.1 q.2.1)).comp hp

theorem decode_law (m : Mask k) {β β₀ : Tape}
    (h : ∀ e, (∀ i, m e i = true) → β₀ e = β e) (ha : Active m) :
    MeasurePreserving (decode m β₀) Martin.fairCoin ((law k β).map (observe m)) := by
  have hd : Measurable (decode m β₀) :=
    continuous_decode.measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine ⟨hd, ?_⟩
  rw [← (encode_law m β ha).map_eq, Measure.map_map hd (encode_law m β ha).measurable]
  exact congrArg (fun f ↦ (law k β).map f) (funext fun ω ↦ decode_encode m h ω)

/-- After the addresses are integrated back in, the resulting tape is
still fair and is independent of the entire address tuple. No hypothesis
about conull slices is applied with the addresses held fixed. -/
theorem encode_prod_law {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (β : Tape) {m : Y → Mask k}
    (hm : Measurable m) (ha : ∀ᵐ y ∂ν, Active (m y)) :
    MeasurePreserving
      (fun p : Y × Sample k β ↦ (p.1, encode (m p.1) (observe (m p.1) p.2)))
      (ν.prod (law k β)) (ν.prod Martin.fairCoin) := by
  let F := fun p : Y × Sample k β ↦ (p.1, encode (m p.1) (observe (m p.1) p.2))
  have hm' : Measurable (fun p : Y × Sample k β ↦ m p.1) := hm.comp measurable_fst
  have hf : Measurable F :=
    measurable_fst.prodMk (measurable_encode.comp (hm'.prodMk
      ((measurable_observe β).comp (hm'.prodMk measurable_snd))))
  refine ⟨hf, ?_⟩
  ext S hS
  rw [Measure.map_apply hf hS, Measure.prod_apply (hf hS), Measure.prod_apply hS]
  refine lintegral_congr_ae ?_
  filter_upwards [ha] with y hy
  have hsy : MeasurableSet (Prod.mk y ⁻¹' S) := (measurable_const.prodMk measurable_id) hS
  exact (encode_law (m y) β hy).measure_preimage hsy.nullMeasurableSet

end
end PFJ.Pack
