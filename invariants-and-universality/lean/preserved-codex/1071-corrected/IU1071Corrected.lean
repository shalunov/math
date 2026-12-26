import IUPrintedDegreeLaws855Fused
import LNInjectiveCover

/-!
# Finite readout, corrected Lemma 10.7.1

Printed source at shalunov/math 6d5bb162bec74392cf1aa49f36d5e4911d2a20d0,
invariants-and-universality/Source/iu-viii-main-decoder.tex, lines 14–88.

The two book imports are from 5a85ee0f9bf56b034a0bec8ce13534fd9b281432.
The marked LNInjectiveCover port credits @dbenbenn, Prove2me submission
b7756c7d-c36e-441e-b816-2bf0dc5300bd, from prove2me/formalpedia
919d330fa98a790175cff0dde487f3b2602b875f under Apache-2.0.

The three claims below use the same full-carrier tagging. Readout selection is
measurable and performed offline. The decoders themselves take only the selected
readouts, the finite table and the two input records.
-/

namespace IU1071Corrected

open Set Filter MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.Chapter4.Eggleston (cantorXorShift cantorBitXor)

/-- The bit before the self-delimiting fiber number is the physical origin bit. -/
def tagged {k : ℕ} (e : ℕ ≃ ℤ × PhysicalColumnGroup) (y : Cantor × Fin k → Cantor)
    (tag : Cantor × Fin k → ℕ) (p : Cantor × Fin k) : Cantor :=
  taggedPhysicalRecord (p.1 (e.symm (0, 1))) (tag p) (y p)

/-- Number the fibers on the whole Borel carrier. The final factorization transports
any measurable instruction vector to tagged records via the inverse on the Borel range. -/
theorem exists_tagged (e : ℕ ≃ ℤ × PhysicalColumnGroup) {k : ℕ}
    (G : Set Cantor) (hG : MeasurableSet G)
    (y : Cantor × Fin k → Cantor)
    (hy : Measurable (fun p : {p : Cantor × Fin k // p.1 ∈ G} => y p.val))
    (hfib : ∀ q : Cantor, {p : Cantor × Fin k | p.1 ∈ G ∧ y p = q}.Countable) :
    ∃ tag : Cantor × Fin k → ℕ, Measurable tag ∧
      Set.InjOn (tagged e y tag) {p : Cantor × Fin k | p.1 ∈ G} ∧
      ∃ Y : Cantor × Fin k → Cantor, Measurable Y ∧ (∀ p, p.1 ∈ G → Y p = y p) ∧
        ∀ {Z : Type} [MeasurableSpace Z] [Nonempty Z] (f : Cantor × Fin k → Z),
          Measurable f → ∃ g : Cantor → Z, Measurable g ∧
            ∀ p, p.1 ∈ G → g (tagged e y tag p) = f p := by
  classical
  let X : Set (Cantor × Fin k) := {p | p.1 ∈ G}
  have hX : MeasurableSet X := measurable_fst hG
  let : StandardBorelSpace X := hX.standardBorel
  let F : X → Cantor := fun p => y p.val
  have hF : Measurable F := hy
  have hcount (q : Cantor) : (F ⁻¹' {q}).Countable := by
    refine ((hfib q).preimage (show Function.Injective (Subtype.val : X → Cantor × Fin k)
      from Subtype.val_injective)).mono ?_
    exact fun p hp => ⟨p.property, hp⟩
  obtain ⟨S, hS, hInj, hcover⟩ :=
    LusinNovikov.exists_injOn_cover_of_countable_fibers hF hcount
  have covered (p : X) : ∃ n, p ∈ S n := by
    apply mem_iUnion.mp
    rw [hcover]
    exact mem_univ p
  let t (p : X) := Nat.find (covered p)
  have ht : Measurable t := measurable_find covered hS
  have hi := MeasurableEmbedding.subtype_coe hX
  let tag := Function.extend (Subtype.val : X → Cantor × Fin k) t (fun _ => 0)
  have htag : Measurable tag := hi.measurable_extend ht measurable_const
  have etag (p : X) : tag p.val = t p := hi.injective.extend_apply _ _ p
  let R (p : X) := tagged e y tag p.val
  have hR : Measurable R := by
    have hbit : Measurable (fun w : Cantor => w (e.symm (0, 1))) := measurable_pi_apply _
    exact taggedPhysicalRecord_measurable (hbit.comp (measurable_fst.comp hi.measurable))
      (htag.comp hi.measurable) hF
  have hRi : Function.Injective R := by
    intro p q he
    have ht' : t p = t q := by
      have h := congrArg readPhysicalTag he
      simpa only [R, tagged, readPhysicalTag_exact, etag] using h
    have hF' : F p = F q := by
      simpa only [R, tagged, stripPhysicalTag_exact, F] using congrArg stripPhysicalTag he
    have hp : p ∈ S (t p) := Nat.find_spec (covered p)
    have hq : q ∈ S (t q) := Nat.find_spec (covered q)
    exact hInj (t p) hp (ht'.symm ▸ hq) hF'
  let Y := Function.extend (Subtype.val : X → Cantor × Fin k) F (fun _ _ => false)
  refine ⟨tag, htag, ?_, Y, hi.measurable_extend hF measurable_const, ?_, ?_⟩
  · intro p hp q hq he
    exact congrArg Subtype.val (hRi (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) he)
  · intro p hp
    exact hi.injective.extend_apply F (fun _ _ => false) ⟨p, hp⟩
  · intro Z _ _ f hf
    have emb := hR.measurableEmbedding hRi
    let read : range R → Z := fun r => f (emb.equivRange.symm r).val
    have hr : Measurable read := hf.comp (hi.measurable.comp emb.equivRange.symm.measurable)
    have incl := MeasurableEmbedding.subtype_coe emb.measurableSet_range
    obtain ⟨g, hg, eg⟩ := incl.exists_measurable_extend hr (fun _ => inferInstance)
    refine ⟨g, hg, ?_⟩
    intro p hp
    let x : X := ⟨p, hp⟩
    change g (R x) = f x.val
    calc
      g (R x) = read ⟨R x, mem_range_self x⟩ := congrFun eg ⟨R x, mem_range_self x⟩
      _ = f x.val := by
        change f (emb.equivRange.symm ⟨R x, mem_range_self x⟩).val = f x.val
        rw [emb.equivRange_symm_apply_mk]

/-- Search in order of readout index, then child label. If none applies, index zero
and child zero give a measurable default. -/
theorem choose_pair {k : ℕ} (hk : 0 < k)
    (R : ℕ → Fin k → Set (Cantor × Fin k)) (hR : ∀ j a, MeasurableSet (R j a)) :
    ∃ f : Cantor × Fin k → ℕ × Fin k, Measurable f ∧
      ∀ p, (∃ j a, p ∈ R j a) → p ∈ R (f p).1 (f p).2 := by
  classical
  let pair (n : ℕ) : ℕ × Fin k := (n / k, ⟨n % k, Nat.mod_lt _ hk⟩)
  let A (n : ℕ) := R (pair n).1 (pair n).2
  have hA (n : ℕ) : MeasurableSet (A n) := hR _ _
  have existsIdx (p : Cantor × Fin k) : ∃ n, p ∈ A n ∨ p ∉ ⋃ j, A j := by
    by_cases h : p ∈ ⋃ j, A j
    · obtain ⟨n, hn⟩ := mem_iUnion.mp h
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr h⟩
  have hm := measurable_find existsIdx
    (fun n => (hA n).union (MeasurableSet.iUnion hA).compl)
  refine ⟨fun p => pair (Nat.find (existsIdx p)), (measurable_of_countable pair).comp hm, ?_⟩
  rintro p ⟨j, a, h⟩
  have he : pair (a.val + k * j) = (j, a) := by
    apply Prod.ext
    · exact (Nat.add_mul_div_left _ _ hk).trans (by rw [Nat.div_eq_of_lt a.isLt, zero_add])
    · exact Fin.ext ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt a.isLt))
  apply (Nat.find_spec (existsIdx p)).resolve_right
  intro hn
  apply hn
  exact mem_iUnion.mpr ⟨a.val + k * j, by simpa only [A, he] using h⟩

section BorelReadout

variable (D : ℕ → Set Cantor) (θ : ∀ j, D j → Cantor)

/-- Test a partial readout on its domain before testing equality of the output. -/
theorem borelGraph_measurable (hD : ∀ j, MeasurableSet (D j))
    (hθ : ∀ j, Measurable (θ j)) (j : ℕ) :
    MeasurableSet {p : Cantor × Cantor | ∃ h : p.1 ∈ D j, θ j ⟨p.1,h⟩ = p.2} := by
  let f (x : Cantor) : Cantor := if h : x ∈ D j then θ j ⟨x,h⟩ else fun _ => false
  have hf : Measurable f := (hθ j).dite measurable_const (hD j)
  have he : {p : Cantor × Cantor | ∃ h : p.1 ∈ D j, θ j ⟨p.1,h⟩ = p.2} =
      Prod.fst ⁻¹' D j ∩ {p : Cantor × Cantor | f p.1 = p.2} := by
    ext p
    by_cases h : p.1 ∈ D j <;> simp [f,h]
  rw [he]
  exact (measurable_fst (hD j)).inter (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)

/-- Run exactly the selected readout, returning the zero tape off its domain. -/
noncomputable def borelStep (t : ℕ × Bool × ℕ) (x : Cantor) : Cantor :=
  if h : x ∈ D t.1 then taggedPhysicalRecord t.2.1 t.2.2 (θ t.1 ⟨x,h⟩)
  else fun _ => false

variable {n : ℕ} (T : (Fin n → Bool) → Fin 64 → ℕ × Bool × ℕ)

/-- A missing unary delimiter also defaults to the zero tape. -/
noncomputable def borelChild (x : Cantor) (s : Fin 64) : Cantor :=
  if ∃ k, x (k+1) = false then borelStep D θ (T (fun a => x a.val) s) (stripPhysicalTag x)
  else fun _ => false

theorem borelChild_eq (d b : Bool) (u v : ℕ) (x : Cantor) (s : Fin 64) (j : ℕ)
    (hT : T (fun a => taggedPhysicalRecord d u x a.val) s = (j,b,v)) (h : x ∈ D j) :
    borelChild D θ T (taggedPhysicalRecord d u x) s =
      taggedPhysicalRecord b v (θ j ⟨x,h⟩) := by
  have hdel : ∃ k, taggedPhysicalRecord d u x (k+1) = false :=
    ⟨u, (unaryTaggedTail_valid x u).2.1⟩
  rw [borelChild, ite_eq_left hdel, hT, stripPhysicalTag_exact]
  simp only [borelStep, dite_eq_left h]

theorem borelChild_measurable (hD : ∀ j, MeasurableSet (D j))
    (hθ : ∀ j, Measurable (θ j)) (s : Fin 64) :
    Measurable (fun x => borelChild D θ T x s) := by
  have hdel : MeasurableSet {x : Cantor | ∃ k, x (k+1) = false} := by
    rw [show {x : Cantor | ∃ k, x (k+1) = false} =
        ⋃ k, {x : Cantor | x (k+1) = false} by ext x; simp]
    exact MeasurableSet.iUnion fun k => measurableSet_eq_fun (measurable_pi_apply (k+1))
      measurable_const
  have hstep : Measurable (fun p : (ℕ × Bool × ℕ) × Cantor => borelStep D θ p.1 p.2) := by
    apply measurable_from_prod_countable_right
    intro t
    have htag : Measurable (fun z : D t.1 =>
        taggedPhysicalRecord t.2.1 t.2.2 (θ t.1 z)) :=
      taggedPhysicalRecord_measurable measurable_const measurable_const (hθ t.1)
    exact htag.dite measurable_const (hD t.1)
  have hp : Measurable (fun x : Cantor => fun i : Fin n => x i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have ht := (measurable_of_countable (fun p => T p s)).comp hp
  exact Measurable.ite hdel (hstep.comp (ht.prodMk stripPhysicalTag_measurable)) measurable_const

/-- Use the public 33-vote rule with false as the default in a tie. -/
def borelVote (v : Fin 64 → Bool) : Bool := (majorityVote (fun s => some (v s))).getD false

noncomputable def borelQuery : ℕ → Cantor × Cantor → Bool
  | 0, p => Bool.xor (p.1 0) (p.2 0)
  | m+1, p => borelVote (fun s => borelQuery m
      (borelChild D θ T p.1 s, borelChild D θ T p.2 s))

noncomputable def borelDecode (p : Cantor × Cantor) : Cantor :=
  fun m => borelQuery D θ T m p

/-- Changing domains and readouts away from the finite table has no effect, even
on malformed inputs. The dependent pair records a domain together with its map. -/
theorem borelDecode_selected (D' : ℕ → Set Cantor) (θ' : ∀ j, D' j → Cantor)
    (h : ∀ p s, (⟨D (T p s).1, θ (T p s).1⟩ : Σ A : Set Cantor, A → Cantor) =
      ⟨D' (T p s).1, θ' (T p s).1⟩) :
    borelDecode D θ T = borelDecode D' θ' T := by
  have hstep (p : Fin n → Bool) (s : Fin 64) :
      borelStep D θ (T p s) = borelStep D' θ' (T p s) :=
    congrArg (fun q : Σ A : Set Cantor, A → Cantor =>
      borelStep (fun _ => q.1) (fun _ => q.2) (T p s)) (h p s)
  have hchild : borelChild D θ T = borelChild D' θ' T := by
    funext x s
    simp only [borelChild, hstep]
  have hquery (m : ℕ) : borelQuery D θ T m = borelQuery D' θ' T m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      funext p
      simp only [borelQuery, hchild, ih]
  funext p m
  exact congrFun (hquery m) p

theorem borelDecode_measurable (hD : ∀ j, MeasurableSet (D j))
    (hθ : ∀ j, Measurable (θ j)) : Measurable (borelDecode D θ T) := by
  apply measurable_pi_iff.mpr
  intro m
  change Measurable (borelQuery D θ T m)
  induction m with
  | zero =>
    have hl : Measurable (fun p : Cantor × Cantor => p.1 0) :=
      (measurable_pi_apply 0).comp measurable_fst
    have hr : Measurable (fun p : Cantor × Cantor => p.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    exact (measurable_of_countable (fun b : Bool × Bool => Bool.xor b.1 b.2)).comp (hl.prodMk hr)
  | succ m ih =>
    have hv : Measurable (fun p : Cantor × Cantor => fun s : Fin 64 =>
        borelQuery D θ T m (borelChild D θ T p.1 s, borelChild D θ T p.2 s)) := by
      apply Measurable.of_eval
      intro s
      have hs := borelChild_measurable D θ T hD hθ s
      exact ih.comp ((hs.comp measurable_fst).prodMk (hs.comp measurable_snd))
    exact (measurable_of_countable borelVote).comp hv

/-- The common failure event controls all pairs, even when their child labels differ. -/
theorem borelDecode_correct {W C I : Type*}
    (advance : C → C) (child : Fin 64 → W → W) (mask : C → W → W)
    (parentBad : C → Set W) (record : W × I → Cantor) (target : C → ℕ → Bool)
    (hTarget : ∀ c m, target (advance c) m = target c (m+1))
    (lead : ∀ c w i j, w ∉ parentBad c →
      Bool.xor (record (w,i) 0) (record (mask c w,j) 0) = target c 0)
    (read : ∀ c w i j s, w ∉ parentBad c → ∃ a b : I,
      borelChild D θ T (record (w,i)) s = record (child s w,a) ∧
      borelChild D θ T (record (mask c w,j)) s = record (mask (advance c) (child s w),b))
    (m : ℕ) (c : C) (w : W) (i j : I)
    (h : w ∉ rosterDecoderFailure advance child parentBad m c) :
    borelDecode D θ T (record (w,i), record (mask c w,j)) m = target c m := by
  induction m generalizing c w i j with
  | zero => exact lead c w i j h
  | succ m ih =>
    let A := rosterDecoderFailure advance child parentBad m (advance c)
    have hp : w ∉ parentBad c := fun hx => h (Or.inl hx)
    have hlow : childOccupancy child A w < 32 := lt_of_not_ge fun hx => h (Or.inr hx)
    let good := Finset.univ.filter (fun s : Fin 64 => child s w ∉ A)
    have hnum : childOccupancy child A w + good.card = 64 := by
      simpa only [childOccupancy, good, Finset.card_univ, Fintype.card_fin] using
        (Finset.univ : Finset (Fin 64)).card_filter_add_card_filter_not (fun s => child s w ∈ A)
    have hgood : 33 ≤ good.card := by omega
    let v (s : Fin 64) := some (borelQuery D θ T m
      (borelChild D θ T (record (w,i)) s, borelChild D θ T (record (mask c w,j)) s))
    have hwin : majorityVote v = some (target c (m+1)) := by
      apply (majorityVote_exact _ _).mpr
      refine hgood.trans (Finset.card_le_card ?_)
      intro s hs
      have hg : child s w ∉ A := (Finset.mem_filter.mp hs).2
      obtain ⟨a,b,hl,hr⟩ := read c w i j s hp
      apply (mem_visibleVotes _ _ _).mpr
      dsimp only [v]
      rw [hl, hr, ← hTarget c m]
      exact congrArg some (ih (advance c) (child s w) a b hg)
    change (majorityVote v).getD false = target c (m+1)
    rw [hwin]
    rfl

end BorelReadout

/-! Oracle ingress. All operations below transform source expressions.
The only numerical oracle is the supplied parent record. -/

namespace Ingress

/-- Search positions 1, 2, ... for the delimiter, returning its position minus one. -/
def tagLength : Expr := .mu (.comp .oracle (.comp .succ .right))

theorem tagLength_eval (d : Bool) (u : ℕ) (x : Cantor) (i : ℕ) :
    Evaluates (fun m => (taggedPhysicalRecord d u x m).toNat) tagLength i u := by
  let q : Baire := fun m => (taggedPhysicalRecord d u x m).toNat
  have test (j : ℕ) :
      Evaluates q (.comp .oracle (.comp .succ .right)) (Nat.pair i j)
        (unaryTaggedTail u x j).toNat := by
    refine evaluates_comp.mpr ⟨j + 1, evaluates_comp.mpr ⟨j, ?_, ?_⟩, ?_⟩
    · exact (evaluates_right_exact _ _ _).mpr (by rw [Nat.unpair_pair])
    · exact (evaluates_succ_exact _ _ _).mpr rfl
    · exact (evaluates_oracle_exact _ _ _).mpr rfl
  obtain ⟨ones, stop, _⟩ := unaryTaggedTail_valid x u
  refine evaluates_mu.mpr ⟨?_, fun j hj => ⟨1, Nat.zero_lt_one, ?_⟩⟩
  · have h := test u
    rw [stop] at h
    exact h
  · have h := test j
    rw [ones j hj] at h
    exact h

/-- Starting just after the delimiter, advance once per requested raw position. -/
def address : Expr :=
  .prim (.comp .succ (.comp .succ tagLength)) (.comp .succ (.comp .right .right))

theorem address_eval (d : Bool) (u : ℕ) (x : Cantor) (i : ℕ) :
    Evaluates (fun m => (taggedPhysicalRecord d u x m).toNat)
      address (Nat.pair 0 i) (u + 2 + i) := by
  induction i with
  | zero =>
    refine evaluates_prim_zero.mpr (evaluates_comp.mpr ⟨u + 1,
      evaluates_comp.mpr ⟨u, tagLength_eval d u x 0, ?_⟩, ?_⟩)
    · exact (evaluates_succ_exact _ _ _).mpr rfl
    · exact (evaluates_succ_exact _ _ _).mpr rfl
  | succ i ih =>
    refine evaluates_prim_succ.mpr ⟨u + 2 + i, ih,
      evaluates_comp.mpr ⟨u + 2 + i,
        evaluates_comp.mpr ⟨Nat.pair i (u + 2 + i), ?_, ?_⟩, ?_⟩⟩
    · exact (evaluates_right_exact _ _ _).mpr (by rw [Nat.unpair_pair])
    · exact (evaluates_right_exact _ _ _).mpr (by rw [Nat.unpair_pair])
    · exact (evaluates_succ_exact _ _ _).mpr rfl

def queryTail : Expr := .comp .oracle (.comp address (.pair .zero lazyIdentity))

theorem queryTail_eval (d : Bool) (u : ℕ) (x : Cantor) (i : ℕ) :
    Evaluates (fun m => (taggedPhysicalRecord d u x m).toNat) queryTail i (x i).toNat := by
  refine evaluates_comp.mpr ⟨u + 2 + i,
    evaluates_comp.mpr ⟨Nat.pair 0 i, evaluates_pair_iff.mpr
      ⟨0, i, (evaluates_zero_exact _ _ _).mpr rfl, (evaluates_identity_exact _ _ _).mpr rfl,
       rfl⟩, address_eval d u x i⟩, ?_⟩
  apply (evaluates_oracle_exact _ _ _).mpr
  rw [show u + 2 + i = (u + 1 + i) + 1 by omega]
  exact congrArg Bool.toNat ((unaryTaggedTail_valid x u).2.2 i)

/-- Redirect exactly the oracle reads in the selected expression. -/
def onTail : Expr → Expr
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .oracle => queryTail
  | .pair f g => .pair (onTail f) (onTail g)
  | .comp f g => .comp (onTail f) (onTail g)
  | .prim f g => .prim (onTail f) (onTail g)
  | .mu f => .mu (onTail f)

theorem onTail_eval (d : Bool) (u : ℕ) (x : Cantor) (c : Expr) :
    ∀ i z, Evaluates (fun m => (x m).toNat) c i z →
      Evaluates (fun m => (taggedPhysicalRecord d u x m).toNat) (onTail c) i z := by
  induction c with
  | zero => exact fun _ _ h => (evaluates_zero_exact _ _ _).mpr ((evaluates_zero_exact _ _ _).mp h)
  | succ => exact fun _ _ h => (evaluates_succ_exact _ _ _).mpr ((evaluates_succ_exact _ _ _).mp h)
  | left => exact fun _ _ h => (evaluates_left_exact _ _ _).mpr ((evaluates_left_exact _ _ _).mp h)
  | right => exact fun _ _ h => (evaluates_right_exact _ _ _).mpr ((evaluates_right_exact _ _ _).mp h)
  | oracle =>
    intro i z h
    rw [← (evaluates_oracle_exact _ _ _).mp h]
    exact queryTail_eval d u x i
  | pair f g hf hg =>
    intro i z h
    obtain ⟨a, b, ha, hb, hz⟩ := evaluates_pair_iff.mp h
    exact evaluates_pair_iff.mpr ⟨a, b, hf _ _ ha, hg _ _ hb, hz⟩
  | comp f g hf hg =>
    intro i z h
    obtain ⟨a, ha, hz⟩ := evaluates_comp.mp h
    exact evaluates_comp.mpr ⟨a, hg _ _ ha, hf _ _ hz⟩
  | prim f g hf hg =>
    have aux (a n z : ℕ) :
        Evaluates (fun m => (x m).toNat) (.prim f g) (Nat.pair a n) z →
        Evaluates (fun m => (taggedPhysicalRecord d u x m).toNat)
          (onTail (.prim f g)) (Nat.pair a n) z := by
      induction n generalizing z with
      | zero =>
        intro h
        exact evaluates_prim_zero.mpr (hf _ _ (evaluates_prim_zero.mp h))
      | succ n ih =>
        intro h
        obtain ⟨r, hr, hz⟩ := evaluates_prim_succ.mp h
        exact evaluates_prim_succ.mpr ⟨r, ih _ hr, hg _ _ hz⟩
    intro i z
    simpa only [Nat.pair_unpair] using aux i.unpair.1 i.unpair.2 z
  | mu f hf =>
    intro i z h
    obtain ⟨hz, hp⟩ := evaluates_mu.mp h
    refine evaluates_mu.mpr ⟨hf _ _ hz, fun j hj => ?_⟩
    obtain ⟨v, hv, he⟩ := hp j hj
    exact ⟨v, hv, hf _ _ he⟩

/-- A zero request reads a constant. Only a successor request enters the payload. -/
def prepend (b : Bool) (c : Expr) : Expr :=
  lazySelect (readoutZeroTest lazyIdentity) (readoutConstant b.toNat)
    (.comp c (readoutPred lazyIdentity))

theorem prepend_zero (p : Baire) (b : Bool) (c : Expr) :
    Evaluates p (prepend b c) 0 b.toNat := by
  have ht := evaluates_readoutZeroTest ((evaluates_identity_exact p 0 0).mpr rfl)
  rw [prepend, evaluates_lazySelect ht]
  exact evaluates_readoutConstant p b.toNat 0

theorem prepend_succ (p : Baire) (b : Bool) (c : Expr) (i z : ℕ)
    (h : Evaluates p c i z) : Evaluates p (prepend b c) (i + 1) z := by
  have hi := (evaluates_identity_exact p (i + 1) (i + 1)).mpr rfl
  rw [prepend, evaluates_lazySelect (evaluates_readoutZeroTest hi)]
  exact evaluates_comp.mpr ⟨i, evaluates_readoutPred hi, h⟩

def unary : ℕ → Expr → Expr
  | 0, c => prepend false c
  | v + 1, c => prepend true (unary v c)

/-- The payload assumption is needed only at the single corresponding tail bit.
It is vacuous throughout the unary header. -/
theorem unary_eval (p : Baire) (v : ℕ) (c : Expr) (y : Cantor) (i : ℕ)
    (h : ∀ j, i = v + 1 + j → Evaluates p c j (y j).toNat) :
    Evaluates p (unary v c) i (unaryTaggedTail v y i).toNat := by
  induction v generalizing i with
  | zero =>
    cases i with
    | zero => exact prepend_zero p false c
    | succ i => exact prepend_succ p false c i _ (h i (by omega))
  | succ v ih =>
    cases i with
    | zero => exact prepend_zero p true (unary v c)
    | succ i =>
      exact prepend_succ p true (unary v c) i _ (ih i (fun j hj => h j (by omega)))

def wrap (c : Expr) (b : Bool) (v : ℕ) : Expr := prepend b (unary v (onTail c))

theorem wrap_eval (d b : Bool) (u v : ℕ) (x y : Cantor) (c : Expr) (i : ℕ)
    (h : ∀ j, i = v + 2 + j → Evaluates (fun m => (x m).toNat) c j (y j).toNat) :
    Evaluates (fun m => (taggedPhysicalRecord d u x m).toNat)
      (wrap c b v) i (taggedPhysicalRecord b v y i).toNat := by
  cases i with
  | zero => exact prepend_zero _ b (unary v (onTail c))
  | succ i =>
    apply prepend_succ _ b (unary v (onTail c)) i
    exact unary_eval _ v _ y i (fun j hj => onTail_eval d u x c j _ (h j (by omega)))

end Ingress

/-- A finite dispatch tree with a single wrapped source expression at each leaf. -/
def oracleCode (P : ℕ → Expr) {n : ℕ} (T : (Fin n → Bool) → Fin 64 → ℕ × Bool × ℕ) : Expr :=
  compileFiniteReadoutTable fun w s =>
    Ingress.wrap (P (T w s).1) (T w s).2.1 (T w s).2.2

/-- Agreement on the finite image of the table gives identical decoder syntax. -/
theorem oracleCode_selected {n : ℕ} (T : (Fin n → Bool) → Fin 64 → ℕ × Bool × ℕ)
    {P P' : ℕ → Expr} (h : ∀ w s, P (T w s).1 = P' (T w s).1) :
    oracleCode P T = oracleCode P' T := by
  unfold oracleCode
  apply congrArg (compileFiniteReadoutTable (n := n))
  funext w s
  rw [h w s]

theorem oracleCode_eval (P : ℕ → Expr) {n : ℕ} (T : (Fin n → Bool) → Fin 64 → ℕ × Bool × ℕ)
    (d b : Bool) (u v : ℕ) (x y : Cantor) (s : Fin 64) (j : ℕ)
    (hT : T (fun a => taggedPhysicalRecord d u x a.val) s = (j, b, v))
    (h : ∀ i, Evaluates (fun m => (x m).toNat) (P j) i (y i).toNat) (i : ℕ) :
    Evaluates (fun m => (taggedPhysicalRecord d u x m).toNat) (oracleCode P T)
      (Nat.pair s.val i) (taggedPhysicalRecord b v y i).toNat := by
  rw [oracleCode, evaluates_compileFiniteReadoutTable, hT]
  exact Ingress.wrap_eval d b u v x y (P j) i (fun a _ => h a)

abbrev Instructions := Fin 64 → ℕ × Bool × ℕ
abbrev Table (n : ℕ) := (Fin n → Bool) → Instructions

/-- There are just finitely many readouts used by a table. -/
theorem finite_indices {n : ℕ} (T : Table n) :
    {j | ∃ w s, (T w s).1 = j}.Finite := by
  exact (finite_range (fun p : (Fin n → Bool) × Fin 64 => (T p.1 p.2).1)).subset
    (by rintro j ⟨w, s, he⟩; exact ⟨(w,s), he⟩)

section Measured
variable {k : ℕ} (e : ℕ ≃ ℤ × PhysicalColumnGroup) (s : Fin 64 ≃ PhysicalLetter)
    (G : Set Cantor) (y : Cantor × Fin k → Cantor) (tag : Cantor × Fin k → ℕ)

/-- A finite instruction at a parent points to a genuine child, including both
components of the child's header. The graph here is a construction-time test. -/
def ValidAt (R : ℕ → Set (Cantor × Cantor)) {n : ℕ} (T : Table n) (w : Cantor) : Prop :=
  w ∈ G ∧ ∀ (i : Fin k) (t : Fin 64), ∃ (j : ℕ) (a : Fin k),
    let z := physicalFreeGroupChild e (s t) w
    T (fun m => tagged e y tag (w,i) m.val) t = (j, z (e.symm (0,1)), tag (z,a)) ∧
      (y (w,i), y (z,a)) ∈ R j

/-- Construct the entire instruction vector on the measurable, defaulted roster.
Choice is performed once, before the approximation and independently of the mask. -/
private theorem make_instructions (hk : 0 < k)
    (Y : Cantor × Fin k → Cantor) (hY : Measurable Y) (htag : Measurable tag)
    (R : ℕ → Set (Cantor × Cantor)) (hR : ∀ j, MeasurableSet (R j)) :
    ∃ f : Cantor × Fin k → Instructions, Measurable f ∧
      ∀ p t, (∃ j a, (Y p, Y (physicalFreeGroupChild e (s t) p.1,a)) ∈ R j) →
        ∃ j a,
          let z := physicalFreeGroupChild e (s t) p.1
          f p t = (j, z (e.symm (0,1)), tag (z,a)) ∧ (Y p, Y (z,a)) ∈ R j := by
  let child (t : Fin 64) := physicalFreeGroupChild e (s t)
  have hc (t : Fin 64) : Measurable (fun p : Cantor × Fin k => child t p.1) :=
    (physicalFreeGroupChild_preserves e (s t)).measurable.comp measurable_fst
  let A (t : Fin 64) (j : ℕ) (a : Fin k) :=
    {p : Cantor × Fin k | (Y p, Y (child t p.1,a)) ∈ R j}
  have hA (t : Fin 64) (j : ℕ) (a : Fin k) : MeasurableSet (A t j a) :=
    (hY.prodMk (hY.comp ((hc t).prodMk measurable_const))) (hR j)
  choose pick hpick hvalid using fun t => choose_pair hk (A t) (hA t)
  let f (p : Cantor × Fin k) (t : Fin 64) :=
    ((pick t p).1, child t p.1 (e.symm (0,1)), tag (child t p.1, (pick t p).2))
  refine ⟨f, measurable_pi_iff.mpr fun t => ?_, ?_⟩
  · have hl : Measurable (fun w : Cantor => w (e.symm (0,1))) := measurable_pi_apply _
    exact (hpick t).fst.prodMk ((hl.comp (hc t)).prodMk
      (htag.comp ((hc t).prodMk (hpick t).snd)))
  · intro p t h
    exact ⟨(pick t p).1, (pick t p).2, rfl, hvalid t p h⟩

/-- Only the approximation uses the defaulted roster. The conclusion of this
lemma refers to the original y, even when its values off G are nonmeasurable. -/
private theorem measured_table (hk : 0 < k) (hG : MeasurableSet G) (hG0 : fairHaar Gᶜ = 0)
    (htag : Measurable tag)
    (Y : Cantor × Fin k → Cantor) (hY : Measurable Y) (eY : ∀ p, p.1 ∈ G → Y p = y p)
    (transport : ∀ f : Cantor × Fin k → Instructions, Measurable f →
      ∃ g : Cantor → Instructions, Measurable g ∧
        ∀ p, p.1 ∈ G → g (tagged e y tag p) = f p)
    (R : ℕ → Set (Cantor × Cantor)) (hR : ∀ j, MeasurableSet (R j))
    (hwit : ∀ᵐ w ∂fairHaar, ∀ (i : Fin k) (t : Fin 64),
      ∃ j a, (y (w,i), y (physicalFreeGroupChild e (s t) w,a)) ∈ R j)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (n : ℕ) (T : Table n) (bad : PhysicalRowMask → Set Cantor),
      (∀ c, MeasurableSet (bad c)) ∧ (∀ c, fairHaar (bad c) ≤ 2 * δ) ∧
      ∀ c w, w ∉ bad c → ValidAt e s G y tag R T w ∧
        ValidAt e s G y tag R T (physicalRosterMask e c w) := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let child (t : Fin 64) := physicalFreeGroupChild e (s t)
  let mask := physicalRosterMask e
  have hM := physicalRosterMask_preserves e
  obtain ⟨f,hf,hvalid⟩ := make_instructions e s tag hk Y hY htag R hR
  obtain ⟨g,hg,eg⟩ := transport f hf
  let record := tagged e Y tag
  have hr : Measurable record := by
    have hl : Measurable (fun w : Cantor => w (e.symm (0,1))) := measurable_pi_apply _
    exact taggedPhysicalRecord_measurable (hl.comp measurable_fst) htag hY
  obtain ⟨n,T,_,hp⟩ :=
    exists_one_table_for_all_actual_masks fairHaar record hr g hg mask hM hδ.ne'
  let Q := {w | ∃ i, T (fun j => record (w,i) j.val) ≠ g (record (w,i))}
  obtain ⟨E,hsub,hE,hE0⟩ := exists_measurable_superset_of_null (ae_iff.mp hwit)
  let N := (E ∪ Gᶜ) ∪ ⋃ t, (child t) ⁻¹' Gᶜ
  have hN : MeasurableSet N :=
    (hE.union hG.compl).union (MeasurableSet.iUnion fun t =>
      (physicalFreeGroupChild_preserves e (s t)).measurable hG.compl)
  have hN0 : fairHaar N = 0 := by
    refine measure_union_null (measure_union_null hE0 hG0) (measure_iUnion_null fun t => ?_)
    have h := physicalFreeGroupChild_preserves e (s t)
    rw [← Measure.map_apply h.measurable hG.compl, h.map_eq, hG0]
  let bad (c : PhysicalRowMask) := (Q ∪ (mask c) ⁻¹' Q) ∪ (N ∪ (mask c) ⁻¹' N)
  have good (w : Cantor) (hq : w ∉ Q) (hn : w ∉ N) : ValidAt e s G y tag R T w := by
    have hw : w ∈ G := by
      by_contra h
      exact hn (Or.inl (Or.inr h))
    have hchild (t) : child t w ∈ G := by
      by_contra h
      exact hn (Or.inr (mem_iUnion.mpr ⟨t,h⟩))
    have ht : ∀ (i : Fin k) (t : Fin 64), ∃ j a, (y (w,i), y (child t w,a)) ∈ R j := by
      by_contra h
      exact hn (Or.inl (Or.inl (hsub h)))
    refine ⟨hw, fun i t => ?_⟩
    have hwit' : ∃ j a, (Y (w,i), Y (child t w,a)) ∈ R j := by
      obtain ⟨j,a,h⟩ := ht i t
      exact ⟨j,a,by rw [eY (w,i) hw, eY (child t w,a) (hchild t)]; exact h⟩
    obtain ⟨j,a,he,hrel⟩ := hvalid (w,i) t hwit'
    have eqn : T (fun m => record (w,i) m.val) = g (record (w,i)) := by
      by_contra h
      exact hq ⟨i,h⟩
    have er : record (w,i) = tagged e y tag (w,i) := by
      unfold record tagged
      rw [eY (w,i) hw]
    rw [er, eg (w,i) hw] at eqn
    refine ⟨j,a,(congrFun eqn t).trans he,?_⟩
    change (Y (w,i), Y (child t w,a)) ∈ R j at hrel
    rw [eY (w,i) hw, eY (child t w,a) (hchild t)] at hrel
    exact hrel
  refine ⟨n,T,bad,fun c => (hp c).1.union (hN.union ((hM c).measurable hN)),?_,?_⟩
  · intro c
    have hm : fairHaar ((mask c) ⁻¹' N) = 0 := by
      rw [← Measure.map_apply (hM c).measurable hN, (hM c).map_eq, hN0]
    refine (measure_union_le (μ := fairHaar) _ _).trans ?_
    rw [measure_union_null hN0 hm, add_zero]
    exact (hp c).2
  · intro c w h
    exact ⟨good w (fun a => h (Or.inl (Or.inl a))) (fun a => h (Or.inr (Or.inl a))),
      good (mask c w) (fun a => h (Or.inl (Or.inr a))) (fun a => h (Or.inr (Or.inr a)))⟩

end Measured

section Claims
variable {k : ℕ} (e : ℕ ≃ ℤ × PhysicalColumnGroup) (s : Fin 64 ≃ PhysicalLetter)
    (G : Set Cantor) (y : Cantor × Fin k → Cantor) (tag : Cantor × Fin k → ℕ)

/-- A common Borel exceptional set for every pair of labels and every output bit,
once the mask is fixed. The arguments of the answer predicate are just the two
tagged records, the requested index, and the bit to be returned. -/
def Recovers (δ : ℝ≥0∞) (answers : Cantor → Cantor → ℕ → Bool → Prop) : Prop :=
  ∀ c : PhysicalRowMask, ∃ B : Set Cantor, MeasurableSet B ∧ fairHaar B ≤ 4 * δ ∧
    ∀ w ∉ B, w ∈ G ∧ physicalRosterMask e c w ∈ G ∧
      ∀ (i j : Fin k) (m : ℕ), answers (tagged e y tag (w,i))
        (tagged e y tag (physicalRosterMask e c w,j)) m (physicalRosterMaskBit c m)

/-- A total readout has the entire space as its domain. -/
noncomputable def totalDecode (θ : ℕ → Cantor → Cantor) {n : ℕ} (T : Table n) :
    Cantor × Cantor → Cantor :=
  borelDecode (fun _ => univ) (fun j x => θ j x.val) T

theorem totalDecode_selected {θ θ' : ℕ → Cantor → Cantor} {n : ℕ} (T : Table n)
    (h : ∀ p t, θ (T p t).1 = θ' (T p t).1) :
    totalDecode θ T = totalDecode θ' T := by
  unfold totalDecode
  apply borelDecode_selected
  intro p t
  rw [h p t]

def TotalBorelClaim : Prop :=
  ∀ θ : ℕ → Cantor → Cantor, (∀ j, Measurable (θ j)) →
    (∀ᵐ w ∂fairHaar, ∀ (i : Fin k) (t : Fin 64),
      ∃ (j : ℕ) (a : Fin k), θ j (y (w,i)) = y (physicalFreeGroupChild e (s t) w,a)) →
    ∀ δ : ℝ≥0∞, 0 < δ → δ < 1/32 →
      ∃ (n : ℕ) (T : (Fin n → Bool) → Fin 64 → ℕ × Bool × ℕ),
        Measurable (totalDecode θ T) ∧
        Recovers e G y tag δ (fun x z m b => totalDecode θ T (x,z) m = b)

def PartialBorelClaim : Prop :=
  ∀ (D : ℕ → Set Cantor) (θ : ∀ j, D j → Cantor),
    (∀ j, MeasurableSet (D j)) → (∀ j, Measurable (θ j)) →
    (∀ᵐ w ∂fairHaar, ∀ (i : Fin k) (t : Fin 64),
      ∃ (j : ℕ) (a : Fin k) (h : y (w,i) ∈ D j),
        θ j ⟨y (w,i),h⟩ = y (physicalFreeGroupChild e (s t) w,a)) →
    ∀ δ : ℝ≥0∞, 0 < δ → δ < 1/32 →
      ∃ (n : ℕ) (T : (Fin n → Bool) → Fin 64 → ℕ × Bool × ℕ),
        Measurable (borelDecode D θ T) ∧
        Recovers e G y tag δ (fun x z m b => borelDecode D θ T (x,z) m = b)

def tape (x : Cantor) : ℕ → ℕ := fun m => (x m).toNat

def PartialOracleClaim : Prop :=
  ∀ P : ℕ → Expr,
    (∀ᵐ w ∂fairHaar, ∀ (i : Fin k) (t : Fin 64),
      ∃ (j : ℕ) (a : Fin k), ∀ m : ℕ,
        Evaluates (tape (y (w,i))) (P j) m (y (physicalFreeGroupChild e (s t) w,a) m).toNat) →
    ∀ δ : ℝ≥0∞, 0 < δ → δ < 1/32 →
      ∃ (n : ℕ) (T : (Fin n → Bool) → Fin 64 → ℕ × Bool × ℕ),
        (∀ x z : Cantor, Nat.RecursiveIn (rootPairOracleBank (tape x) (tape z))
          (fun m => (twoRecordPartialDecode (oracleCode P T) (tape x) (tape z) m).map Bool.toNat)) ∧
        Recovers e G y tag δ (fun x z m b =>
          b ∈ twoRecordPartialDecode (oracleCode P T) (tape x) (tape z) m)

private theorem total_of_partial (h : PartialBorelClaim e s G y tag) :
    TotalBorelClaim e s G y tag := by
  intro θ hθ hw δ hd hδ
  refine h (fun _ => univ) (fun j x => θ j x.val) (fun _ => MeasurableSet.univ)
    (fun j => (hθ j).comp measurable_subtype_coe) ?_ δ hd hδ
  filter_upwards [hw] with w hw'
  intro i t
  obtain ⟨j,a,he⟩ := hw' i t
  exact ⟨j,a,mem_univ _,he⟩

end Claims

section Correctness
variable {k : ℕ} (e : ℕ ≃ ℤ × PhysicalColumnGroup) (s : Fin 64 ≃ PhysicalLetter)
    (G : Set Cantor) (y : Cantor × Fin k → Cantor) (tag : Cantor × Fin k → ℕ)
    (bad : PhysicalRowMask → Set Cantor)

private theorem leading (c : PhysicalRowMask) (w : Cantor) (i j : Fin k) (_ : w ∉ bad c) :
    Bool.xor (tagged e y tag (w,i) 0) (tagged e y tag (physicalRosterMask e c w,j) 0) =
      physicalRosterMaskBit c 0 := by
  change Bool.xor (w (e.symm (0,1))) (physicalRosterMask e c w (e.symm (0,1))) = _
  simp only [physicalRosterMask, cantorXorShift, physicalRowMaskTape, Equiv.apply_symm_apply,
    physicalRosterMaskBit, Nat.cast_zero]
  cases w (e.symm (0,1)) <;> cases c 0 <;> simp [cantorBitXor]

/-- The second child uses the shifted mask. Neither computation needs the mask,
and the two child labels need not be the same. -/
private theorem paired_children (step : Fin 64 → Cantor → Cantor → Prop)
    {R : ℕ → Set (Cantor × Cantor)} {n : ℕ} {T : Table n}
    (hgood : ∀ c w, w ∉ bad c →
      ValidAt e s G y tag R T w ∧ ValidAt e s G y tag R T (physicalRosterMask e c w))
    (hstep : ∀ d b u v x z t j,
      T (fun m => taggedPhysicalRecord d u x m.val) t = (j,b,v) → (x,z) ∈ R j →
      step t (taggedPhysicalRecord d u x) (taggedPhysicalRecord b v z))
    (c : PhysicalRowMask) (w : Cantor) (i j : Fin k) (t : Fin 64) (h : w ∉ bad c) :
    ∃ a b : Fin k,
      step t (tagged e y tag (w,i)) (tagged e y tag (physicalFreeGroupChild e (s t) w,a)) ∧
      step t (tagged e y tag (physicalRosterMask e c w,j))
        (tagged e y tag (physicalRosterMask e (physicalRosterMaskShift c)
          (physicalFreeGroupChild e (s t) w),b)) := by
  have one (x) (hx : ValidAt e s G y tag R T x) (l) :
      ∃ a, step t (tagged e y tag (x,l)) (tagged e y tag (physicalFreeGroupChild e (s t) x,a)) := by
    obtain ⟨r,a,ht,hr⟩ := hx.2 l t
    exact ⟨a,hstep _ _ _ _ _ _ t r ht hr⟩
  obtain ⟨hl,hr⟩ := hgood c w h
  obtain ⟨a,ha⟩ := one w hl i
  obtain ⟨b,hb⟩ := one _ hr j
  rw [physicalRosterMask_correct] at hb
  exact ⟨a,b,ha,hb⟩

/-- Apply the public Walsh expansion estimate to the increasing Borel envelopes.
At depth zero the envelope already contains both parents' carrier exceptions. -/
private theorem recover_of_levels {δ : ℝ≥0∞} (hδ : δ < 1/32)
    (hm : ∀ c, MeasurableSet (bad c)) (hb : ∀ c, fairHaar (bad c) ≤ 2 * δ)
    (hG : ∀ c w, w ∉ bad c → w ∈ G ∧ physicalRosterMask e c w ∈ G)
    (answers : Cantor → Cantor → ℕ → Bool → Prop)
    (correct : ∀ m c w (i j : Fin k),
      w ∉ rosterDecoderFailure physicalRosterMaskShift
        (fun t => physicalFreeGroupChild e (s t)) bad m c →
      answers (tagged e y tag (w,i)) (tagged e y tag (physicalRosterMask e c w,j))
        m (physicalRosterMaskBit c m)) :
    Recovers e G y tag δ answers := by
  intro c
  let child (t : Fin 64) := physicalFreeGroupChild e (s t)
  have hc (t) : Measurable (child t) := (physicalFreeGroupChild_preserves e (s t)).measurable
  let A := rosterDecoderFailure physicalRosterMaskShift child bad
  have hsmall : 4 * δ ≤ 1 / 8 := by
    apply (ENNReal.le_div_iff_mul_le (.inr one_ne_zero) (.inr ENNReal.one_ne_top)).mpr
    have hh : δ * 32 ≤ 1 :=
      (ENNReal.le_div_iff_mul_le (.inr one_ne_zero) (.inr ENNReal.one_ne_top)).mp hδ.le
    rw [mul_comm 4 δ, mul_assoc, show (4 : ℝ≥0∞) * 8 = 32 by norm_num]
    exact hh
  refine ⟨⋃ m, A m c, MeasurableSet.iUnion (fun m =>
    rosterDecoderFailure_measurable physicalRosterMaskShift child bad hc hm m c), ?_, ?_⟩
  · exact rosterDecoderFailure_budget physicalRosterMaskShift child bad hc hm fairHaar hsmall hb
      (printed_physical_free_group_expansion_fin64_831 e s) c
  · intro w hw
    have h (m : ℕ) : w ∉ A m c := fun ha => hw (mem_iUnion.mpr ⟨m,ha⟩)
    obtain ⟨hl,hr⟩ := hG c w (h 0)
    exact ⟨hl,hr,fun i j m => correct m c w i j (h m)⟩

end Correctness

/-- Corrected Lemma 10.7.1. The joint map is Borel and countable-to-one on
the specified carrier. All three modalities use the very same fiber tags. -/
theorem printed_finite_readout_10_7_1
    {k : ℕ} (hk : 0 < k)
    (e : ℕ ≃ ℤ × PhysicalColumnGroup) (s : Fin 64 ≃ PhysicalLetter)
    (G : Set Cantor) (hG : MeasurableSet G) (hG0 : fairHaar Gᶜ = 0)
    (y : Cantor × Fin k → Cantor)
    (hy : Measurable (fun p : {p : Cantor × Fin k // p.1 ∈ G} => y p.val))
    (hfib : ∀ q : Cantor,
      {p : Cantor × Fin k | p.1 ∈ G ∧ y p = q}.Countable) :
    ∃ tag : Cantor × Fin k → ℕ, Measurable tag ∧
      Set.InjOn (tagged e y tag) {p : Cantor × Fin k | p.1 ∈ G} ∧
      TotalBorelClaim e s G y tag ∧
      PartialBorelClaim e s G y tag ∧
      PartialOracleClaim e s G y tag := by
  obtain ⟨tag,htag,hinj,Y,hY,eY,transport⟩ := exists_tagged e G hG y hy hfib
  have select := measured_table e s G y tag hk hG hG0 htag Y hY eY (transport (Z := Instructions))
  let child (t : Fin 64) := physicalFreeGroupChild e (s t)
  let record := tagged e y tag
  have partialBorel : PartialBorelClaim e s G y tag := by
    intro D θ hD hθ hwit δ hd hδ
    let R (j : ℕ) := {p : Cantor × Cantor | ∃ h : p.1 ∈ D j, θ j ⟨p.1,h⟩ = p.2}
    obtain ⟨n,T,bad,hm,hb,hgood⟩ := select R (borelGraph_measurable D θ hD hθ) hwit hd
    refine ⟨n,T,borelDecode_measurable D θ T hD hθ,?_⟩
    have read := paired_children e s G y tag bad (fun t x z => borelChild D θ T x t = z)
      hgood (by
        intro d b u v x z t j ht hr
        obtain ⟨h,he⟩ := hr
        rw [borelChild_eq D θ T d b u v x t j ht h, he])
    exact recover_of_levels e s G y tag bad hδ hm hb
      (fun c w h => ⟨(hgood c w h).1.1,(hgood c w h).2.1⟩) _
      (borelDecode_correct D θ T physicalRosterMaskShift child (physicalRosterMask e) bad
        record physicalRosterMaskBit physicalRosterMaskBit_shift (leading e y tag bad) read)
  refine ⟨tag,htag,hinj,total_of_partial e s G y tag partialBorel,partialBorel,?_⟩
  intro P hwit δ hd hδ
  let R (j : ℕ) := {p : Cantor × Cantor | ∀ m, Evaluates (tape p.1) (P j) m (p.2 m).toNat}
  -- The stock graph lemma intersects the finite-output tests from evaluates_borel.
  have hR (j : ℕ) : MeasurableSet (R j) :=
    matchesTape_measurable Prod.fst Prod.snd measurable_fst measurable_snd (P j)
  obtain ⟨n,T,bad,hm,hb,hgood⟩ := select R hR hwit hd
  let code := oracleCode P T
  refine ⟨n,T,fun x z => twoRecordDecoder_recursiveIn_actual code (tape x) (tape z),?_⟩
  have read := paired_children e s G y tag bad
    (fun t x z => ∀ m, Evaluates (tape x) code (Nat.pair t.val m) (z m).toNat)
    hgood (oracleCode_eval P T)
  refine recover_of_levels e s G y tag bad hδ hm hb
    (fun c w h => ⟨(hgood c w h).1.1,(hgood c w h).2.1⟩) _ ?_
  intro m c w i j h
  exact twoRecordPartialDecode_correct code _ _ m (physicalRosterMaskBit c m)
    (rosterDecoder_same_clock_certificates physicalRosterMaskShift child (physicalRosterMask e)
      bad record physicalRosterMaskBit physicalRosterMaskBit_shift code
      (leading e y tag bad) read m c w i j h)

end IU1071Corrected

#check IU1071Corrected.printed_finite_readout_10_7_1
#print axioms IU1071Corrected.exists_tagged
#print axioms IU1071Corrected.choose_pair
#print axioms IU1071Corrected.borelGraph_measurable
#print axioms IU1071Corrected.borelChild_eq
#print axioms IU1071Corrected.borelChild_measurable
#print axioms IU1071Corrected.borelDecode_selected
#print axioms IU1071Corrected.borelDecode_measurable
#print axioms IU1071Corrected.borelDecode_correct
#print axioms IU1071Corrected.Ingress.tagLength_eval
#print axioms IU1071Corrected.Ingress.address_eval
#print axioms IU1071Corrected.Ingress.queryTail_eval
#print axioms IU1071Corrected.Ingress.onTail_eval
#print axioms IU1071Corrected.Ingress.prepend_zero
#print axioms IU1071Corrected.Ingress.prepend_succ
#print axioms IU1071Corrected.Ingress.unary_eval
#print axioms IU1071Corrected.Ingress.wrap_eval
#print axioms IU1071Corrected.oracleCode_selected
#print axioms IU1071Corrected.oracleCode_eval
#print axioms IU1071Corrected.finite_indices
#print axioms IU1071Corrected.make_instructions
#print axioms IU1071Corrected.measured_table
#print axioms IU1071Corrected.totalDecode_selected
#print axioms IU1071Corrected.total_of_partial
#print axioms IU1071Corrected.leading
#print axioms IU1071Corrected.paired_children
#print axioms IU1071Corrected.recover_of_levels
#print axioms IU1071Corrected.printed_finite_readout_10_7_1
