import IU924Receiver
import IU922

/-!
# Corollary 9.2.4, The degree of the example
The original domain and projection are those of IU922. The independent
receiver is used through its checked presentation theorem. No assumption
on coarsenings, mixed selection or a reverse reduction is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

section Encoding924

/-! Encoding a sequence of paired naturals by alternating binary and
unrestricted digits. The odd digit retains all information about non-one
first components. Both directions act computably on finite prefixes. -/

namespace IU924
open IU924Types

private def flag (n : ℕ) : ℕ := if n.unpair.1 = 1 then 1 else 0

private def payload (n : ℕ) : ℕ :=
  if n.unpair.1 = 1 then n.unpair.2 else Nat.pair (n.unpair.1 - 1) n.unpair.2

private def unrank (k : ℕ) : ℕ := if k = 0 then 0 else k + 1

private def decodeDigit (b v : ℕ) : ℕ :=
  if b = 1 then Nat.pair 1 v else Nat.pair (unrank v.unpair.1) v.unpair.2

/-- Even digits record the test for first component one. -/
def H (x : B) : B := IU924Types.join (fun i => flag (x i)) (fun i => payload (x i))

/-- The decoder is total, also on inputs outside the binary-digit domain. -/
def R (y : B) : B := fun i => decodeDigit (y (2*i)) (y (2*i+1))

def D : Set B := {y | ∀ i, y (2*i) < 2}

def lifted (N : Set B) : Set B := D ∩ R ⁻¹' N

theorem H_even (x : B) (i : ℕ) :
    H x (2*i) = if (x i).unpair.1 = 1 then 1 else 0 := by
  rw [H, IU924Types.join, ite_eq_left (by omega), show 2*i/2 = i by omega]
  rfl

private theorem H_odd (x : B) (i : ℕ) : H x (2*i+1) = payload (x i) := by
  rw [H, IU924Types.join, ite_eq_right (by omega), show (2*i+1)/2 = i by omega]

theorem H_mem (x : B) : H x ∈ D := by
  intro i
  rw [H_even]
  split <;> decide

private theorem unrank_sub {l : ℕ} (hl : l ≠ 1) : unrank (l-1) = l := by
  unfold unrank
  split <;> omega

private theorem unrank_ne (k : ℕ) : unrank k ≠ 1 := by
  unfold unrank
  split <;> omega

private theorem unrank_pred (k : ℕ) : unrank k - 1 = k := by
  unfold unrank
  split <;> omega

private theorem decode_encode (n : ℕ) : decodeDigit (flag n) (payload n) = n := by
  by_cases h : n.unpair.1 = 1
  · simp only [flag, payload, ite_eq_left h, decodeDigit, ite_true]
    exact (congrArg (fun k => Nat.pair k n.unpair.2) h.symm).trans (Nat.pair_unpair _)
  · simp [flag, payload, h, decodeDigit, unrank_sub h]

private theorem encode_decode (b v : ℕ) (hb : b < 2) :
    flag (decodeDigit b v) = b ∧ payload (decodeDigit b v) = v := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp [flag,payload,decodeDigit,unrank_ne,unrank_pred]
  · simp [flag,payload,decodeDigit]

theorem RH (x : B) : R (H x) = x := by
  funext i
  rw [R,H_even,H_odd]
  exact decode_encode _

theorem HR {y : B} (hy : y ∈ D) : H (R y) = y := by
  have h (i : ℕ) := encode_decode (y (2*i)) (y (2*i+1)) (hy i)
  funext j
  rcases (show ∃ i, j = 2*i ∨ j = 2*i+1 from ⟨j/2,by omega⟩) with ⟨i,rfl|rfl⟩
  · rw [H_even]
    exact (h i).1
  · rw [H_odd]
    exact (h i).2

theorem lift_eq (N : Set B) : H '' N = lifted N := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨H_mem x,show R (H x) ∈ N by rwa [RH]⟩
  · exact fun h => ⟨R y,h.2,HR h.1⟩

theorem contH : Continuous H := by
  apply continuous_pi
  intro j
  by_cases hj : j % 2 = 0
  · simp only [H,IU924Types.join,ite_eq_left hj]
    exact (continuous_of_discreteTopology (f := flag)).comp (continuous_apply _)
  · simp only [H,IU924Types.join,ite_eq_right hj]
    exact (continuous_of_discreteTopology (f := payload)).comp (continuous_apply _)

theorem contR : Continuous R := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun y : B => (y (2*i), y (2*i+1))) :=
    (continuous_apply (2*i)).prodMk (continuous_apply (2*i+1))
  exact (continuous_of_discreteTopology (f := fun p : ℕ × ℕ => decodeDigit p.1 p.2)).comp hc

/-- Two input digits per requested output digit suffice in both directions. -/
def PrefixTrans (f : B → B) : Prop :=
  ∃ g : List ℕ → List ℕ, Computable g ∧ ∀ x n, g (pref x (2*n)) = pref (f x) n

private theorem flag_pr : Primrec flag :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (.const 1)) (.const 1) (.const 0)

private theorem payload_pr : Primrec payload := by
  have hl := Primrec.fst.comp Primrec.unpair
  have hu := Primrec.snd.comp Primrec.unpair
  exact Primrec.ite (Primrec.eq.comp hl (.const 1)) hu
    (Primrec₂.natPair.comp (Primrec.nat_sub.comp hl (.const 1)) hu)

private theorem unrank_pr : Primrec unrank :=
  Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 0) Primrec.succ

private theorem decode_pr : Primrec₂ decodeDigit := by
  have hv : Primrec (fun p : ℕ × ℕ => p.2.unpair) := Primrec.unpair.comp .snd
  exact Primrec.ite (Primrec.eq.comp .fst (.const 1)) (Primrec₂.natPair.comp (.const 1) .snd)
    (Primrec₂.natPair.comp (unrank_pr.comp (Primrec.fst.comp hv)) (Primrec.snd.comp hv))

theorem transH : PrefixTrans H := by
  let g (l : List ℕ) :=
    let n := l.length / 2
    let u := l.take n
    interleave (u.map flag) (u.map payload) n
  have hn : Primrec (fun l : List ℕ => l.length / 2) :=
    Primrec.nat_div.comp .list_length (.const 2)
  have hu := Primrec.list_take.comp hn .id
  have hg : Primrec g := interleave_comp
    (hu.list_map (flag_pr.comp .snd).to₂) (hu.list_map (payload_pr.comp .snd).to₂) hn
  refine ⟨g,hg.to_comp,fun x n => ?_⟩
  simp only [g,pref_len,show 2*n/2 = n by omega,pref_take x (show n ≤ 2*n by omega)]
  have hm (v : ℕ → ℕ) : (pref x n).map v = pref (fun i => v (x i)) n := by
    rw [pref,List.map_map]
    rfl
  rw [hm,hm,interleave_spec]
  rfl

theorem transR : PrefixTrans R := by
  let g (l : List ℕ) := (List.range (l.length/2)).map fun i =>
    decodeDigit (l.getD (2*i) 0) (l.getD (2*i+1) 0)
  have hn : Primrec (fun l : List ℕ => l.length / 2) :=
    Primrec.nat_div.comp .list_length (.const 2)
  have he : Primrec (fun p : List ℕ × ℕ => 2*p.2) := Primrec.nat_mul.comp (.const 2) .snd
  have hg : Primrec g := Primrec.list_map (Primrec.list_range.comp hn)
    ((decode_pr.comp ((Primrec.list_getD 0).comp .fst he)
      ((Primrec.list_getD 0).comp .fst (Primrec.succ.comp he))).to₂)
  refine ⟨g,hg.to_comp,fun x n => ?_⟩
  simp only [g,pref_len,show 2*n/2 = n by omega]
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  rw [get_pref x (show 2*i < 2*n by omega),get_pref x (show 2*i+1 < 2*n by omega)]
  rfl

/-- On a prefix of length `2*i+1` check precisely digit `2*i`. On an
even-length prefix the lookup uses its default zero. -/
theorem recD : RecClosed D := by
  let f (l : List ℕ) := decide (l.getD (2*(l.length/2)) 0 < 2)
  have hi : Primrec (fun l : List ℕ => 2*(l.length/2)) :=
    Primrec.nat_mul.comp (.const 2) (Primrec.nat_div.comp .list_length (.const 2))
  have hf : Primrec f := Primrec.nat_lt.decide.comp ((Primrec.list_getD 0).comp .id hi)
    (.const 2)
  refine ⟨f,hf.to_comp,fun y => ?_⟩
  simp only [f,pref_len,decide_eq_true_eq]
  constructor
  · intro h n
    by_cases hi : 2*(n/2) < n
    · rw [get_pref y hi]
      exact h _
    · have hl : (pref y n).length ≤ 2*(n/2) := by rw [pref_len]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
      decide
  · intro h i
    simpa only [show (2*i+1)/2 = i by omega,get_pref y (Nat.lt_succ_self _)] using h (2*i+1)

/-- Restrict to binary even digits and test the original code on each
decoded prefix. The largest even prefix never reads an incomplete pair. -/
theorem recLift {N : Set B} (h : RecClosed N) : RecClosed (lifted N) := by
  obtain ⟨d,hd,ed⟩ := recD
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨g,hg,eg⟩ := transR
  let even (l : List ℕ) := l.take (2*(l.length/2))
  have he : Primrec even := Primrec.list_take.comp
    (Primrec.nat_mul.comp (.const 2) (Primrec.nat_div.comp .list_length (.const 2))) .id
  let t (l : List ℕ) := d l && f (g (even l))
  have ht : Computable t := Primrec.and.to_comp.comp hd (hf.comp (hg.comp he.to_comp))
  have step (y : B) (n : ℕ) :
      t (pref y n) = true ↔ d (pref y n) = true ∧ f (pref (R y) (n/2)) = true := by
    simp only [t,even,pref_len,pref_take y (show 2*(n/2) ≤ n by omega),eg,Bool.and_eq_true]
  refine ⟨t,ht,fun y => ?_⟩
  change y ∈ D ∧ R y ∈ N ↔ _
  rw [ed y,ef (R y)]
  constructor
  · exact fun hh n => (step y n).mpr ⟨hh.1 n,hh.2 _⟩
  · intro hh
    refine ⟨fun n => ((step y n).mp (hh n)).1,fun n => ?_⟩
    simpa only [show 2*n/2=n by omega] using ((step y (2*n)).mp (hh (2*n))).2

end IU924

end Encoding924

section Codes924

/-!
Conversions between the two lightface presentations at §§9.2.2 and 9.2.4.
Both use the literal list of digits below n as the length-n prefix.
-/

namespace IU924

open IU924Types MeasureTheory

private theorem same_pref : Brief922.pref = IU924Types.pref := rfl

/-- Read one parity of a word. Only complete pairs of digits are used. -/
private def parity (d : ℕ) (s : List ℕ) : List ℕ :=
  (List.range (s.length / 2)).map (fun i => s.getD (2*i + d) 0)

private theorem parity_comp (d : ℕ) : Primrec (parity d) :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_div.comp .list_length (.const 2)))
    (((Primrec.list_getD 0).comp .fst
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .snd) (.const d))).to₂)

private theorem parity_pref (w : B) (n d : ℕ) (hd : d ≤ 1) :
    parity d (pref w n) = pref (fun i => w (2*i + d)) (n/2) := by
  rw [parity,pref_len]
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  exact get_pref w (by omega)

/-- A single interleaved input and two simultaneous input prefixes give
equivalent analytic tests. The witness is unchanged in both directions. -/
private theorem an_iff {P : B → B → Prop} :
    IU924Types.Sigma {w | P (pair w).1 (pair w).2} ↔ Brief922.an P := by
  constructor
  · rintro ⟨f,hf,he⟩
    let g (p : Brief922.S × Brief922.S × Brief922.S) :=
      f (interleave p.1 p.2.1 p.1.length,p.2.2)
    have hg : Computable g := hf.comp
      ((interleave_comp Primrec.fst (Primrec.fst.comp .snd) (Primrec.list_length.comp .fst)).pair
        (Primrec.snd.comp .snd)).to_comp
    refine ⟨fun p => g p = true, ComputablePred.computable_iff.mpr ⟨g,hg,rfl⟩, ?_⟩
    intro x y
    simp only [same_pref,g,pref_len,interleave_spec]
    simpa only [Set.mem_ofPred_eq,pair_join] using he (join x y)
  · rintro ⟨t,ht,he⟩
    obtain ⟨f,hf,rfl⟩ := ComputablePred.computable_iff.mp ht
    let g (p : List ℕ × List ℕ) :=
      f (parity 0 p.1,parity 1 p.1,p.2.take (p.1.length / 2))
    have hg : Computable g := by
      have hn : Primrec (fun p : List ℕ × List ℕ => p.1.length / 2) :=
        Primrec.nat_div.comp (Primrec.list_length.comp .fst) (.const 2)
      exact hf.comp (((parity_comp 0).comp .fst).pair
        (((parity_comp 1).comp .fst).pair (Primrec.list_take.comp hn .snd))).to_comp
    have step (w z : B) (n : ℕ) :
        g (pref w n,pref z n) =
          f (pref (pair w).1 (n/2),pref (pair w).2 (n/2),pref z (n/2)) := by
      simp only [g,parity_pref w n 0 (by decide),parity_pref w n 1 le_rfl,
        pref_len,pref_take z (Nat.div_le_self n 2)]
      rfl
    refine ⟨g,hg,fun w => ?_⟩
    simp only [Set.mem_ofPred_eq,he,same_pref,step]
    apply exists_congr
    intro z
    exact ⟨fun hz n => hz (n/2),fun hz n => by
      simpa only [show 2*n/2 = n by omega] using hz (2*n)⟩

theorem db_iff {P : B → B → Prop} : IU924Types.DB P ↔ Brief922.delta P :=
  and_congr (an_iff (P := P)) (an_iff (P := fun x y => ¬ P x y))

/-- A discrete parameter needs no additional Baire-space input. To remove
the dummy input, supply a computable zero prefix of the witness's length. -/
private theorem anNat_iff {A : Brief922.K → Prop} :
    ES (fun k (_ : B) => A k) ↔ Brief922.anNat A := by
  constructor
  · rintro ⟨f,hf,he⟩
    let g (p : Brief922.K × Brief922.S) :=
      f (p.1,pref (fun _ => 0) p.2.length,p.2)
    have hg : Computable g := by
      have hz : Primrec (fun p : Brief922.K × Brief922.S => pref (fun _ => 0) p.2.length) :=
        Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp .snd))
          (Primrec.const 0).to₂
      exact hf.comp (Primrec.fst.pair (hz.pair .snd)).to_comp
    refine ⟨fun p => g p = true, ComputablePred.computable_iff.mpr ⟨g,hg,rfl⟩, ?_⟩
    intro k
    simp only [same_pref,g,pref_len]
    exact he k (fun _ => 0)
  · rintro ⟨t,ht,he⟩
    obtain ⟨f,hf,rfl⟩ := ComputablePred.computable_iff.mp ht
    exact ⟨fun p => f (p.1,p.2.2),hf.comp (Computable.fst.pair (Computable.snd.comp .snd)),
      fun k _ => he k⟩

/-- Select query index zero in the uniformly coded constant sequence. -/
theorem eff_of_uniform {μ : IU924Types.Law} (h : IU924Types.Uniform (fun _ => μ)) :
    Brief922.eff (μ : Measure B) := by
  have hu : ED (fun k (_ : B) => Brief922.cut (μ : Measure B) k) :=
    (Mixture.lower_ed h).pull (f := fun k : Brief922.K => (0,k))
      ((Computable.const 0).pair .id)
  exact ⟨inferInstance,anNat_iff.mp hu.1,anNat_iff.mp hu.2⟩

/-- The same discrete cut answers every law index in a constant sequence. -/
theorem uniform_of_eff {μ : IU924Types.Law} (h : Brief922.eff (μ : Measure B)) :
    IU924Types.Uniform (fun _ => μ) := by
  have hu : ED (fun k (_ : B) => Brief922.cut (μ : Measure B) k) :=
    ⟨anNat_iff.mpr h.2.1,anNat_iff.mpr h.2.2⟩
  exact Mixture.uniform_of_lower (hu.pull (Computable.snd (α := ℕ)))

end IU924

end Codes924

section Cube924

/-! Transport the actual extension set and the two row relations through
the receiver's pairing homeomorphism. The free mask consists exactly of
the unassigned cells of the original condition. -/

namespace IU924

open Set InvariantsUniversality InvariantsUniversality.PrimeExtension
open InvariantsUniversality.Effective.KW922Eval

abbrev Rows := ℕ → ℕ → Bool

def flatten (w : Rows) : IU924Types.W := IU924Types.rowPresentation.symm w

@[simp] theorem rows_flatten (w : Rows) : IU924Types.rowPresentation (flatten w) = w :=
  IU924Types.rowPresentation.apply_symm_apply w

@[simp] theorem flatten_rows (x : IU924Types.W) : flatten (IU924Types.rowPresentation x) = x :=
  IU924Types.rowPresentation.symm_apply_apply x

@[simp] theorem flatten_cell (w : Rows) (r k : ℕ) :
    flatten w (Nat.pair r k) = w r k :=
  congrFun (congrFun (rows_flatten w) r) k

private theorem finite_iff_tail (p : ℕ → Prop) :
    {k | p k}.Finite ↔ ∃ K, ∀ k ≥ K, ¬ p k := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := h.bddAbove
    exact ⟨m+1,fun _ hk hp => (Nat.not_le_of_lt hk) (hm hp)⟩
  · rintro ⟨m,hm⟩
    exact (Set.finite_lt_nat m).subset fun k hk => lt_of_not_ge (fun h => hm k h hk)

theorem flatten_F (x y : Rows) : IU924Types.F (flatten x) (flatten y) ↔ IU922.F x y := by
  rw [IU924Types.printed_rows,rows_flatten,rows_flatten,finite_iff_tail]
  simp only [not_infinite,finite_iff_tail,ne_eq,not_not,IU922.F]

/-- Physical columns retain both the row and its inner column index. -/
def physical (x y : Rows) : Set (ℕ × ℕ) :=
  {p | ∃ k, x p.1 (column p.2 k) ≠ y p.1 (column p.2 k)}

theorem changed_flatten (x y : Rows) :
    changedColumns (flatten x) (flatten y) = physical x y := by
  ext ⟨r,c⟩
  rw [IU924Types.printed_columns,rows_flatten,rows_flatten]
  rfl

/-- The same indices encoded by single natural numbers. -/
def physicalCode (x y : Rows) : Set ℕ :=
  {n | ∃ k, x n.unpair.1 (column n.unpair.2 k) ≠ y n.unpair.1 (column n.unpair.2 k)}

theorem changed_flatten_code (x y : Rows) :
    Nat.unpair ⁻¹' changedColumns (flatten x) (flatten y) = physicalCode x y := by
  rw [changed_flatten]
  rfl

def mask (q : Q) : Set ℕ := {i | q i.unpair.1 i.unpair.2 = none}

def base (q : Q) : IU924Types.W := fun i => (q i.unpair.1 i.unpair.2).getD false

@[simp] theorem mask_cell (q : Q) (r k : ℕ) :
    Nat.pair r k ∈ mask q ↔ q r k = none := by
  simp [mask]

theorem mask_free {q : Q} (hq : Condition q) : JPCube.LocalFree jpColumn (mask q) := by
  rintro ⟨r,c⟩ hfin
  obtain ⟨m,hm⟩ := (hfin.image jpSlot).bddAbove
  obtain ⟨j,hj,hqj⟩ := hq r c (m + 1)
  have hmem : tripleIndex r c j ∈ mask q ∩ jpColumn ⁻¹' {(r,c)} :=
    ⟨(mask_cell _ _ _).mpr hqj,jpColumn_tripleIndex _ _ _⟩
  have hl : jpSlot (tripleIndex r c j) ≤ m := hm (mem_image_of_mem _ hmem)
  rw [jpSlot_tripleIndex] at hl
  exact Nat.not_le_of_lt hj hl

theorem flatten_mem_cube (q : Q) (w : Rows) :
    flatten w ∈ JPCube.cube (base q) (mask q) ↔ w ∈ IU922.Ext q := by
  constructor
  · intro h r k
    by_cases hn : q r k = none
    · exact Or.inl hn
    right
    have e := h (Nat.pair r k) (fun h' => hn ((mask_cell q r k).mp h'))
    rw [flatten_cell] at e
    simp only [base,Nat.unpair_pair] at e
    rw [e]
    cases hv : q r k with
    | none => exact (hn hv).elim
    | some b => rfl
  · intro h i hi
    have e := (h i.unpair.1 i.unpair.2).resolve_left hi
    change w i.unpair.1 i.unpair.2 = (q i.unpair.1 i.unpair.2).getD false
    rw [e]
    rfl

/-- Equality holds for every partial assignment, independently of freeness. -/
theorem flatten_ext (q : Q) :
    flatten '' IU922.Ext q = JPCube.cube (base q) (mask q) := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (flatten_mem_cube q w).mpr hw
  · intro hx
    refine ⟨IU924Types.rowPresentation x, (flatten_mem_cube q _).mp ?_, flatten_rows x⟩
    rwa [flatten_rows]

theorem hasCube {A : Set Rows} {q : Q} (hq : Condition q) (hs : IU922.Ext q ⊆ A) :
    IU924Types.HasCube (flatten '' A) := by
  refine ⟨base q,mask q,mask_free hq,?_⟩
  rw [← flatten_ext]
  exact image_mono hs

end IU924

end Cube924

section Reindex924

/-!
Effective substitution on the original finite-word codes. Reading a word of
length 2n suffices for n output digits. At an odd stage the last digit is
ignored, so no monotonicity assumption on the old predicate is needed.
-/

open IU924Types

namespace IU924

theorem rc_iff {N : Set B} : Brief922.rc N ↔ RecClosed N := by
  constructor
  · rintro ⟨t,⟨inst,h⟩,e⟩
    exact ⟨_,h,fun x => (e x).trans (forall_congr' fun _ => decide_eq_true_iff.symm)⟩
  · rintro ⟨f,h,e⟩
    have c : ComputablePred (fun u => f u = true) := by
      apply Computable.computablePred
      exact h.of_eq (by simp)
    exact ⟨_,c,e⟩

variable {u v : B → B} {A : B → B → Prop}

theorem an_pre
    (hu : ∃ f : List ℕ → List ℕ, Computable f ∧ ∀ x n, f (pref x (2*n)) = pref (u x) n)
    (hv : ∃ g : List ℕ → List ℕ, Computable g ∧ ∀ y n, g (pref y (2*n)) = pref (v y) n)
    (h : Brief922.an A) : Brief922.an (fun x y => A (u x) (v y)) := by
  obtain ⟨f,hf,ef⟩ := hu
  obtain ⟨g,hg,eg⟩ := hv
  obtain ⟨t,⟨dec,ht⟩,et⟩ := h
  let s (p : Brief922.S × Brief922.S × Brief922.S) :=
    let n := p.1.length / 2
    (f (p.1.take (2*n)),g (p.2.1.take (2*n)),p.2.2.take n)
  have hs : Computable s := by
    have hn : Primrec (fun p : Brief922.S × Brief922.S × Brief922.S => p.1.length / 2) :=
      Primrec.nat_div.comp (Primrec.list_length.comp .fst) (.const 2)
    have hd := Primrec.nat_mul.comp (Primrec.const 2) hn
    exact (hf.comp (Primrec.list_take.comp hd .fst).to_comp).pair
      ((hg.comp (Primrec.list_take.comp hd (Primrec.fst.comp .snd)).to_comp).pair
        (Primrec.list_take.comp hn (Primrec.snd.comp .snd)).to_comp)
  have step (x y z : B) (n : ℕ) :
      s (Brief922.pref x n, Brief922.pref y n, Brief922.pref z n) =
        (Brief922.pref (u x) (n/2), Brief922.pref (v y) (n/2), Brief922.pref z (n/2)) := by
    change s (pref x n,pref y n,pref z n) = (pref _ _,pref _ _,pref _ _)
    have hd : 2*(n/2) ≤ n := by omega
    simp only [s,pref_len,pref_take x hd,pref_take y hd,ef,eg,pref_take z (Nat.div_le_self n 2)]
  refine ⟨fun p => t (s p),⟨fun p => dec (s p),ht.comp hs⟩,fun x y => ?_⟩
  simp only [et]
  apply exists_congr
  intro z
  constructor
  · intro hz n
    rw [step]
    exact hz _
  · intro hz n
    simpa only [step,show 2*n/2 = n by omega] using hz (2*n)

theorem delta_pre
    (hu : ∃ f : List ℕ → List ℕ, Computable f ∧ ∀ x n, f (pref x (2*n)) = pref (u x) n)
    (hv : ∃ g : List ℕ → List ℕ, Computable g ∧ ∀ y n, g (pref y (2*n)) = pref (v y) n)
    (h : Brief922.delta A) : Brief922.delta (fun x y => A (u x) (v y)) :=
  ⟨an_pre hu hv h.1,an_pre hu hv h.2⟩

theorem delta_left
    (hu : ∃ f : List ℕ → List ℕ, Computable f ∧ ∀ x n, f (pref x (2*n)) = pref (u x) n)
    (h : Brief922.delta A) : Brief922.delta (fun x y => A (u x) y) := by
  refine delta_pre (v := id) hu ⟨fun w => w.take (w.length/2),?_,?_⟩ h
  · exact (Primrec.list_take.comp
      (Primrec.nat_div.comp Primrec.list_length (.const 2)) Primrec.id).to_comp
  · intro x n
    simp only [pref_len, show 2*n/2 = n by omega]
    exact pref_take x (by omega)

end IU924

end Reindex924

section Original924

/-!
Only the original three whole-field choices are supplied by §9.2.2.
Transport them to the receiver's coding space. The ordinary selector is
needed outside the range of the coding homeomorphism.
-/

namespace IU924

open IU924Types Function MeasureTheory
open scoped Classical

variable {N : Set B}

theorem proj_H (x : B) : proj (H x) = flatten (IU922.proj x) := by
  funext i
  change (H x (2*i) % 2 == 1) = ((x (Nat.pair i.unpair.1 i.unpair.2)).unpair.1 == 1)
  rw [H_even,Nat.pair_unpair]
  by_cases h : (x i).unpair.1 = 1
  · simp [h]
  · simp [h,beq_eq_false_iff_ne.mpr h]

theorem H_lift (x : B) : H x ∈ lifted N ↔ x ∈ N := by
  change H x ∈ D ∧ R (H x) ∈ N ↔ _
  rw [RH,and_iff_right (H_mem x)]

theorem proj_R {x : B} (h : x ∈ D) : flatten (IU922.proj (R x)) = proj x := by
  rw [← proj_H,HR h]

theorem lifted_presents {A : Set Rows} (hn : Brief922.rc N)
    (hp : IU922.proj '' N = A) : Presents (flatten '' A) (lifted N) := by
  have c := recLift (rc_iff.mp hn)
  refine ⟨c,IU922.closed (rc_iff.mpr c),fun _ hx => hx.1,?_⟩
  rw [← lift_eq,Set.image_image,← hp,Set.image_image]
  simp only [proj_H]

theorem original_iff (N : Set B) (x y : B) :
    (IU922.E N).r x y ↔ Pull (lifted N) F (H x) (H y) := by
  have inj : Injective H := LeftInverse.injective RH
  change x = y ∨ x ∈ N ∧ y ∈ N ∧ IU922.F (IU922.proj x) (IU922.proj y) ↔ _
  rw [Pull,inj.eq_iff,H_lift,H_lift,proj_H,proj_H,flatten_F]

theorem good_iff {P : B → Set B} : Brief922.good (fun x y => y ∈ P x) ↔ OneTest P := by
  constructor
  · rintro (⟨μ,hm,h⟩ | h)
    · exact .inl ⟨⟨μ,hm.1⟩,uniform_of_eff hm,h⟩
    · exact .inr h
  · rintro (⟨μ,hm,h⟩ | h)
    · exact .inl ⟨_,eff_of_uniform hm,h⟩
    · exact .inr h

theorem one_comp {P : B → Set B} (h : OneTest P) (f : B → B) :
    OneTest (fun x => P (f x)) := by
  rcases h with ⟨μ,m,h⟩ | h | h
  · exact .inl ⟨μ,m,fun x => h (f x)⟩
  · exact .inr (.inl fun x => h (f x))
  · exact .inr (.inr fun x => h (f x))

/-- Exactly the selector component used from the upstream theorem. -/
def From922 (N : Set B) : Prop :=
  ∀ P : B → B → Prop, Brief922.delta P →
    (∀ x y, (IU922.E N).r x y → P x = P y) → Brief922.good P →
    ∃ s : B → B, Brief922.delta (fun x y => s x = y) ∧
      (∀ x, P x (s x)) ∧ ∀ x ∈ N, ∀ y ∈ N, s x = s y

theorem lifted_select (hs : From922 N) : OriginalSelect (lifted N) := by
  intro P hp hi ht
  have h : Brief922.delta (fun x y => y ∈ P x) := db_iff.mp hp
  have h' : Brief922.delta (fun x y => y ∈ P (H x)) := delta_left transH h
  have inv (x y : B) (e : (IU922.E N).r x y) :
      (fun z => z ∈ P (H x)) = (fun z => z ∈ P (H y)) := by
    rw [hi _ _ ((original_iff _ _ _).mp e)]
  obtain ⟨s,d,p,k⟩ := hs _ h' inv (good_iff.mpr (one_comp ht H))
  obtain ⟨t,g,q⟩ := IU922.RealTests.ordinary_selector h (good_iff.mpr ht)
  let f (x : B) := if x ∈ D then s (R x) else t x
  have same (x : B) (hx : x ∈ lifted N) (y : B) (hy : y ∈ lifted N) : f x = f y := by
    simp only [f,ite_eq_left hx.1,ite_eq_left hy.1]
    exact k _ hx.2 _ hy.2
  refine ⟨f,DB.byCases (s := fun x => s (R x)) (t := t) recD.delta
    (db_iff.mpr (delta_left (u := R) (A := fun x y => s x = y) transR d)) (db_iff.mpr g),?_,?_,same⟩
  · intro x
    by_cases hx : x ∈ D
    · rw [show f x = s (R x) from ite_eq_left hx]
      have a : s (R x) ∈ P (H (R x)) := p (R x)
      rwa [HR hx] at a
    · rw [show f x = t x from ite_eq_right hx]
      exact q x
  · rintro x y (rfl|⟨hx,hy,_⟩)
    · rfl
    · exact same x hx y hy

end IU924

end Original924

section Transport924

/-!
Return the receiver's conclusions to the original coordinates. In particular,
all fields and output values below are functions on the original Baire space.
-/

namespace IU924

open IU924Types Function MeasureTheory InvariantsUniversality.PrimeExtension

variable {N : Set B}

/-- The original singleton-off-domain convention. -/
def rowPull (N : Set B) (T : Rows → Rows → Prop) (x y : B) : Prop :=
  x = y ∨ x ∈ N ∧ y ∈ N ∧ T (IU922.proj x) (IU922.proj y)

def onBits (T : Rows → Rows → Prop) (x y : W) : Prop :=
  T (rowPresentation x) (rowPresentation y)

/-- A lightface test of the two rows read in order of paired cell indices. -/
def rowDelta (T : Rows → Rows → Prop) : Prop :=
  Brief922.delta (fun x y => T (rowPresentation (bits x)) (rowPresentation (bits y)))

def qualifying (P : B → B → Prop) : Prop :=
  Brief922.good P ∨
    ∃ μ : ℕ → Law, Uniform μ ∧ ∀ x,
      (∃ n, 0 < (μ n : Measure B) {y | P x y}) ∨
      ¬IsMeagre {y | P x y} ∨
      ({y | P x y} : Set B).Nonempty ∧ IsSigmaCompact {y | P x y}

def choices (N : Set B) (E : B → B → Prop) : Prop :=
  ∀ P : B → B → Prop, Brief922.delta P →
    (∀ x y, E x y → P x = P y) → qualifying P →
    ∃ s : B → B, Brief922.delta (fun x y => s x = y) ∧ Measurable s ∧
      (∀ x, P x (s x)) ∧ (∀ x y, E x y → s x = s y) ∧
      ∃ a : B, ∀ x ∈ N, s x = a

theorem qual_comp {P : B → B → Prop} (h : qualifying P) (f : B → B) :
    Qual (fun x => {y | P (f x) y}) := by
  rcases h with h | ⟨μ,m,h⟩
  · have a : OneTest (fun x => {y | P x y}) := good_iff.mp h
    rcases one_comp a f with b | b | b
    · exact .inl b
    · exact .inr (.inl b)
    · exact .inr (.inr (.inl b))
  · exact .inr (.inr (.inr ⟨μ,m,fun x => h (f x)⟩))

theorem row_iff (N : Set B) (T : Rows → Rows → Prop) (x y : B) :
    rowPull N T x y ↔ Pull (lifted N) (onBits T) (H x) (H y) := by
  have inj : Injective H := LeftInverse.injective RH
  simp only [rowPull,Pull,inj.eq_iff,H_lift,proj_H,onBits,rows_flatten]

theorem back_choices {E : B → B → Prop} {S : W → W → Prop}
    (e : ∀ x y, E x y ↔ Pull (lifted N) S (H x) (H y))
    (h : Select (lifted N) (Pull (lifted N) S)) : choices N E := by
  intro P hp hi hq
  have inv (x y : B) (a : Pull (lifted N) S x y) :
      {z | P (R x) z} = {z | P (R y) z} := by
    have b : E (R x) (R y) := by
      rw [e]
      rcases a with rfl | ⟨hx,hy,hxy⟩
      · exact .inl rfl
      rw [HR hx.1,HR hy.1]
      exact .inr ⟨hx,hy,hxy⟩
    rw [hi _ _ b]
  obtain ⟨s,d,p,i,k⟩ := h _ (db_iff.mpr (delta_left transR hp)) inv (qual_comp hq R)
  have g : Brief922.delta (fun x y => s (H x) = y) :=
    delta_left (u := H) (A := fun x y => s x = y) transH (db_iff.mp d)
  refine ⟨fun x => s (H x),g,IU922.measurable_selector g,?_,fun x y a => i _ _ ((e x y).mp a),?_⟩
  · intro x
    have a : P (R (H x)) (s (H x)) := p (H x)
    rwa [RH] at a
  · by_cases ne : N.Nonempty
    · obtain ⟨y,hy⟩ := ne
      exact ⟨s (H y),fun x hx => k _ (H_lift x |>.mpr hx) _ (H_lift y |>.mpr hy)⟩
    · exact ⟨fun _ => 0,fun x hx => (ne ⟨x,hx⟩).elim⟩

def allCoarsenings (N : Set B) : Prop :=
  ∀ T : Rows → Rows → Prop, Equivalence T → MeasurableSet {p : Rows × Rows | T p.1 p.2} →
    (∀ x y, IU922.F x y → T x y) →
    Equivalence (rowPull N T) ∧
    MeasurableSet {p : B × B | rowPull N T p.1 p.2} ∧
    (∀ x ∈ N, ∀ y ∈ N, rowPull N T x y ↔ T (IU922.proj x) (IU922.proj y)) ∧
    (∀ x ∉ N, ∀ y, rowPull N T x y ↔ x = y) ∧
    (rowDelta T → Brief922.delta (rowPull N T)) ∧ choices N (rowPull N T)

theorem back_coarsenings (h : Result (lifted N)) : allCoarsenings N := by
  intro T et mt ht
  have e : Equivalence (onBits T) :=
    ⟨fun _ => et.refl _,fun a => et.symm a,fun a b => et.trans a b⟩
  have m : MeasurableSet {p : W × W | onBits T p.1 p.2} :=
    ((rowPresentation.continuous.measurable.comp measurable_fst).prodMk
      (rowPresentation.continuous.measurable.comp measurable_snd)) mt
  have co (x y : W) (f : F x y) : onBits T x y := by
    apply ht
    rw [← flatten_F,flatten_rows,flatten_rows]
    exact f
  obtain ⟨a,b,c,d⟩ := h.2.2.2.2.2.2 _ e m co
  have l := row_iff N T
  refine ⟨⟨fun x => (l x x).mpr (a.refl _),fun {x y} hxy =>
    (l y x).mpr (a.symm ((l x y).mp hxy)),fun {x y z} hxy hyz =>
    (l x z).mpr (a.trans ((l x y).mp hxy) ((l y z).mp hyz))⟩,?_,?_,?_,?_,back_choices l d⟩
  · simp only [l]
    exact ((contH.measurable.comp measurable_fst).prodMk
      (contH.measurable.comp measurable_snd)) b
  · intro x hx y hy
    constructor
    · rintro (rfl|⟨_,_,a⟩)
      · exact et.refl _
      · exact a
    · exact fun g => .inr ⟨hx,hy,g⟩
  · intro x hx y
    exact ⟨fun a => a.resolve_right fun g => hx g.1,Or.inl⟩
  · intro hd
    have w : DW (onBits T) := db_iff.mpr hd
    have g := delta_pre transH transH (db_iff.mp (c w))
    have eq : rowPull N T = (fun x y => Pull (lifted N) (onBits T) (H x) (H y)) :=
      funext fun x => funext fun y => propext (l x y)
    rwa [eq]

end IU924

end Transport924

section Degree924

namespace IU924

open IU924Types Function MeasureTheory InvariantsUniversality.PrimeExtension

/-- The actual homeomorphism on the closed domains. -/
def domainEquiv (N : Set B) : N ≃ₜ lifted N where
  toFun x := ⟨H x,(H_lift _).mpr x.property⟩
  invFun y := ⟨R y,y.property.2⟩
  left_inv x := Subtype.ext (RH x)
  right_inv y := Subtype.ext (HR y.property.1)
  continuous_toFun := (contH.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (contR.comp continuous_subtype_val).subtype_mk _

variable {N : Set B}

theorem proj_equiv (y : lifted N) :
    flatten (IU922.proj ((domainEquiv N).symm y)) = proj y := proj_R y.property.1

def back (e : W → lifted N) (x : Rows) : N := (domainEquiv N).symm (e (flatten x))

def reductions (N : Set B) (e : Rows → N) (T : Rows → Rows → Prop) : Prop :=
  (∀ x y : N, rowPull N T x y ↔ T (IU922.proj x) (IU922.proj y)) ∧
  (∀ x y, T x y ↔ rowPull N T (e x) (e y))

theorem reductions_back {e : W → lifted N} {S : W → W → Prop} {T : Rows → Rows → Prop}
    (h : Both (lifted N) e S) (ht : ∀ x y, S (flatten x) (flatten y) ↔ T x y) :
    reductions N (back e) T := by
  have eq (x y : N) :
      rowPull N T x y ↔ Pull (lifted N) S (domainEquiv N x) (domainEquiv N y) := by
    change rowPull N T x y ↔ Pull (lifted N) S (H x) (H y)
    have inj : Injective H := LeftInverse.injective RH
    simp only [Pull,rowPull,inj.eq_iff,H_lift,proj_H,ht]
  constructor
  · intro x y
    rw [eq,h.1]
    change S (proj (H x)) (proj (H y)) ↔ _
    rw [proj_H,proj_H,ht]
  · intro x y
    rw [eq,back,back,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,← h.2,ht]

def comparison (I J : BitIdeal ℕ) (x y : Rows) : Prop :=
  (primeCompose I J).Rel (flatten x) (flatten y)

/-- The existential for the embedding precedes the universal quantifiers
for the entire family of prime comparisons. -/
def sameEmbedding (N : Set B) : Prop :=
  ∃ e : Rows → N, Continuous e ∧ Injective e ∧ Measurable e ∧
    (∀ x y, physical (IU922.proj (e x)) (IU922.proj (e y)) = physical x y) ∧
    reductions N e IU922.F ∧ ∀ I J : BitIdeal ℕ, reductions N e (comparison I J)

theorem back_embedding (h : Result (lifted N)) : sameEmbedding N := by
  obtain ⟨e,c,i,_,k,f,a⟩ := h.2.2.2.2.2.1
  have ce : Continuous (back e) :=
    (domainEquiv N).symm.continuous.comp (c.comp rowPresentation.symm.continuous)
  have ie : Injective (back e) :=
    (domainEquiv N).symm.injective.comp (i.comp rowPresentation.symm.injective)
  refine ⟨back e,ce,ie,ce.measurable,?_,reductions_back f flatten_F,
    fun I J => reductions_back (a I J) (fun _ _ => Iff.rfl)⟩
  intro x y
  rw [← changed_flatten,← changed_flatten x,back,back,proj_equiv,proj_equiv,k]

theorem back_nonsmooth (h : Result (lifted N)) :
    ¬ ∃ g : N → B, Measurable g ∧ ∀ x y : N, (IU922.E N).r x y ↔ g x = g y := by
  rintro ⟨g,m,r⟩
  apply h.2.2.2.1
  refine ⟨g ∘ (domainEquiv N).symm,m.comp (domainEquiv N).symm.continuous.measurable,?_⟩
  intro x y
  simp only [comp_apply,← r,original_iff]
  change _ ↔ Pull (lifted N) F (H (R x)) (H (R y))
  rw [HR x.property.1,HR y.property.1]

structure OriginalResult (N : Set B) : Prop where
  equiv : Equivalence (IU922.E N).r
  effective : Brief922.delta (IU922.E N).r
  selects : choices N (IU922.E N).r
  nonsmooth : ¬ ∃ g : N → B, Measurable g ∧ ∀ x y : N, (IU922.E N).r x y ↔ g x = g y
  projection : Measurable (fun x : N => IU922.proj x)
  reverse : sameEmbedding N
  coarser : allCoarsenings N

theorem back_result (h : Result (lifted N)) : OriginalResult N := by
  have a := original_iff N
  have eq : (IU922.E N).r = fun x y => Pull (lifted N) F (H x) (H y) :=
    funext fun x => funext fun y => propext (a x y)
  refine ⟨(IU922.E N).iseqv,?_,back_choices a h.2.2.1,back_nonsmooth h,
    IU922.cont_proj.measurable.comp measurable_subtype_coe,back_embedding h,back_coarsenings h⟩
  rw [eq]
  exact delta_pre transH transH (db_iff.mp h.2.1)

end IU924

end Degree924

section Endpoint924

namespace IU924

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory IU922

/-- The full matrix of the upstream existential, without any 9.2.4 conclusion. -/
def Witnessed (J : Set ℕ) (L : ℕ → Q) (t : ℕ × S → Prop) : Prop :=
  coIndex J t ∧ (∀ j ∈ J, GraphCode j (tags (L j))) ∧
  Chain L ∧ (∀ j, Condition (L j)) ∧ Supports (C J L) ∧
  analytic (C J L) ∧ (∀ x y, F x y → x ∈ C J L → y ∈ C J L) ∧
  Condition (lower L) ∧ Ext (lower L) ⊆ C J L ∧
  proj '' N t = C J L ∧ rc (N t) ∧
  delta (E (N t)).r ∧ MeasurableSet {p : X × X | (E (N t)).r p.1 p.2} ∧
  (∀ x y, (E (N t)).r x y → x ∈ N t → y ∈ N t) ∧
  (∀ x ∈ N t, ∀ y ∈ N t, (E (N t)).r x y ↔ F (proj x) (proj y)) ∧
  (∀ x ∉ N t, ∀ y, (E (N t)).r x y ↔ x = y) ∧
  ¬Smooth (Setoid.comap (fun x : N t => x.val) (E (N t))) ∧ ¬Smooth (E (N t)) ∧
  ∀ P : X → X → Prop, delta P →
    (∀ x y, (E (N t)).r x y → P x = P y) → good P →
    ∃ (s : X → X) (a : X), delta (fun x y => s x = y) ∧ Measurable s ∧
      TypicalConstantSelection.Hyperarithmetic a ∧ (∀ x, P x (s x)) ∧
      (∀ x y, (E (N t)).r x y → s x = s y) ∧ ∀ x ∈ N t, s x = a

/-- Fix the example *before* any use of the degree theorem. -/
noncomputable def fixedJ := IU922.simultaneous_with_witnesses.choose
noncomputable def fixedL := IU922.simultaneous_with_witnesses.choose_spec.choose
noncomputable def fixedT := IU922.simultaneous_with_witnesses.choose_spec.choose_spec.choose

theorem fixed_example : Witnessed fixedJ fixedL fixedT :=
  IU922.simultaneous_with_witnesses.choose_spec.choose_spec.choose_spec

theorem rowPull_F (A : Set X) : rowPull A IU922.F = (IU922.E A).r := rfl

/-- The unchanged receiver is used once, on the image of the original N.
The returned reductions and selectors live on the original domain. -/
theorem bind_example {J : Set ℕ} {L : ℕ → Q} {t : ℕ × S → Prop}
    (hw : Witnessed J L t) : OriginalResult (IU922.N t) := by
  obtain ⟨_,_,_,_,_,_,_,hq,hc,hp,hn,_,_,_,_,_,_,_,hs⟩ := hw
  have h : From922 (IU922.N t) := by
    intro P d i g
    obtain ⟨s,a,c,_,_,p,_,k⟩ := hs P d i g
    exact ⟨s,c,p,fun x hx y hy => (k x hx).trans (k y hy).symm⟩
  exact back_result (IU924Types.of_presentation (hasCube hq hc)
    (lifted_presents hn hp) (lifted_select h))

/-- Corollary 9.2.4, The degree of the example (inv:kwdegree). -/
theorem printed_degree_of_example_9_2_4 :
    Witnessed fixedJ fixedL fixedT ∧ IsClosed (IU922.N fixedT) ∧
    OriginalResult (IU922.N fixedT) :=
  ⟨fixed_example,IU922.closed (IU922.common_rc fixed_example.1),bind_example fixed_example⟩

end IU924

end Endpoint924

#print axioms IU924.printed_degree_of_example_9_2_4
