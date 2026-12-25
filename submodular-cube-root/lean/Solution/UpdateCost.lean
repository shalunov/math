import Solution.Bounded

/-! ## The outer projected step
The separator is an external parameter of this accounting. Its calls and
the local indexed-register instructions are counted separately. Rational
widths are proved for arbitrary replies, including replies outside the
specification of the separator. -/
open Finset
namespace Cube.Fit.Project
open Coin
variable {V I : Type} [DecidableEq V] [Fintype I] {v : I → ℚ} {k : ℚ}
  {d n m j T : ℕ}

def stepWidth (d m T : ℕ) :=
  queryWidth d m T + debt d m T + 4*d + 2*m + T + 80

def updateOps (n m : ℕ) := 48 + 2*n + m*(48+4*n)

def updateBits (d n m T : ℕ) :=
  updateOps n m * Coin.tariff (2 * stepWidth d m T)

lemma queryWidth_mono {d' m' T' : ℕ} (hd : d ≤ d') (hm : m ≤ m') (ht : T ≤ T') :
    queryWidth d m T ≤ queryWidth d' m' T' := by
  simp only [queryWidth,debt]
  gcongr

lemma stepWidth_mono {d' m' T' : ℕ} (hd : d ≤ d') (hm : m ≤ m') (ht : T ≤ T') :
    stepWidth d m T ≤ stepWidth d' m' T' := by
  have hu := queryWidth_mono hd hm ht
  unfold stepWidth debt
  gcongr

lemma updateOps_mono {n' m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    updateOps n m ≤ updateOps n' m' := by
  unfold updateOps
  gcongr

lemma scale_bits (T : ℕ) : Small (T+18) (scale T) := by
  have c : Small 8 (200:ℚ) := by unfold Coin.Small; decide +kernel
  have d' : Small 8 (199:ℚ) := by unfold Coin.Small; decide +kernel
  exact (c.div (d'.mul (Small.nat T))).mono (by omega)

theorem scaled_weight_bits (hv : ∀ i, Small d (v i)) (hk : Small d k)
    (hm : Fintype.card I ≤ m) (A : I → Finset V)
    (sep : (I → ℚ) → (I → ℚ) → Finset V) (a b : I → ℚ) (T : ℕ) :
    Small (stepWidth d m T) (scale T * (respond A v k sep a b).2) :=
  ((scale_bits T).mul (respond_bits hv hk A sep a b)).mono (by unfold stepWidth;omega)

/-- Magnitude bound on every final, rescaled rational atom. -/
theorem atom_bits (hv : ∀ i, Small d (v i)) (hk : Small d k)
    (hm : Fintype.card I ≤ m) (ht : calls (Fintype.card I) k ≤ T)
    (A : I → Finset V) (sep : (I → ℚ) → (I → ℚ) → Finset V) :
    ∀ e ∈ atoms A v k sep, Small (stepWidth d m T) e.2 := by
  have aux (j) : ∀ e ∈ (run A v k sep j).atoms, Small (2*d+Fintype.card I+17) e.2 := by
    induction j with
    | zero => simp [run]
    | succ j ih =>
      intro e he
      rw [run,step] at he
      rcases List.mem_cons.mp he with rfl|h
      · exact respond_bits hv hk A sep _ _
      · exact ih _ h
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact ((scale_bits (calls (Fintype.card I) k)).mul (aux _ f hf)).mono
    (by unfold stepWidth;omega)

def pad (k : ℚ) (a b : I → ℚ) (i : I) :=
  b i + total a / width (Fintype.card I) k

/-- Width of inputs, condition and normalized arguments to the one possible
    separator call. The subset sums cover all intermediate accumulators,
    without requiring any particular order of the row scans. -/
structure RequestRegisters (v : I → ℚ) (k : ℚ) (a b : I → ℚ) (W : ℕ) : Prop where
  state : ∀ i, Small W (a i) ∧ Small W (b i)
  goal : Small W (target k)
  amplitude : Small W (width (Fintype.card I) k)
  accum : ∀ U : Finset I, Small W (∑ i ∈ U, a i) ∧ Small W (∑ i ∈ U, b i)
  compare : Small W (target k * total b)
  base : Small W (total a / width (Fintype.card I) k)
  adjusted : ∀ i, Small W (pad k a b i)
  normalizer : ∀ U : Finset I, Small W (∑ i ∈ U, pad k a b i)
  ratios : ∀ i, Small W (a i / v i) ∧ Small W (pad k a b i / v i)
  arguments : ∀ i, Small W ((request v k a b).1 i) ∧ Small W ((request v k a b).2 i)

lemma request_registers (hv : ∀ i, Small d (v i)) (hk : Small d k)
    (hm : Fintype.card I ≤ m) (hj : j ≤ T)
    (A : I → Finset V) (sep : (I → ℚ) → (I → ℚ) → Finset V) :
    let s := run A v k sep j
    RequestRegisters v k s.a s.b (stepWidth d m T) := by
  let s := run A v k sep j
  let r := debt d m T
  let u := m*(r+1)+(d+m+16)+1
  let c := r+u+1
  let W := stepWidth d m T
  have eq : W = (c+d+1+m*(c+1)+1) + r + 4*d + 2*m + T + 80 := rfl
  have hr : debt d (Fintype.card I) j ≤ r := by unfold r debt;gcongr
  have hr' : r ≤ W := by omega
  have hs (i) : Small r (s.a i) ∧ Small r (s.b i) :=
    ⟨((state_bits hv hk A sep j i).1.mono hr),((state_bits hv hk A sep j i).2.mono hr)⟩
  have sz (U : Finset I) : U.card ≤ m := (card_le_univ U).trans hm
  have sa (U : Finset I) : Small (m*(r+1)) (∑ i ∈ U, s.a i) :=
    (Small.sum U (fun i => (hs i).1)).mono (Nat.mul_le_mul_right _ (sz U))
  have sb (U : Finset I) : Small (m*(r+1)) (∑ i ∈ U, s.b i) :=
    (Small.sum U (fun i => (hs i).2)).mono (Nat.mul_le_mul_right _ (sz U))
  have hw : Small (d+m+16) (width (Fintype.card I) k) :=
    (width_bits (Fintype.card I) hk).mono (by omega)
  have hu : Small u (total s.a / width (Fintype.card I) k) := (sa univ).div hw
  have hc (i) : Small c (pad k s.a s.b i) := (hs i).2.add hu
  have leu : m*(r+1) ≤ u := by unfold u;omega
  have lec : r+u+1 = c := rfl
  have ht := queryWidth_mono (d := d) le_rfl hm hj
  have he : queryWidth d (Fintype.card I) j ≤ W :=
    ht.trans (by unfold W stepWidth;omega)
  refine ⟨fun i => ⟨(hs i).1.mono hr', (hs i).2.mono hr'⟩, (target_bits hk).mono (by omega),
    hw.mono (by omega), fun U => ⟨(sa U).mono (by omega),(sb U).mono (by omega)⟩,
    ((target_bits hk).mul (sb univ)).mono (by omega), hu.mono (by omega),
    fun i => (hc i).mono (by omega), fun U => ?_, fun i => ?_, fun i => ?_⟩
  · exact (Small.sum U hc).mono ((Nat.mul_le_mul_right _ (sz U)).trans (by omega))
  · exact ⟨((hs i).1.div (hv i)).mono (by omega),((hc i).div (hv i)).mono (by omega)⟩
  · exact ⟨(query_bits hv hk A sep j i).1.mono he,(query_bits hv hk A sep j i).2.mono he⟩

/-- The local registers after the test set arrives. The statement includes
    both tentative deficits and the results of projecting onto the orthant. -/
structure StepRegisters (A : I → Finset V) (v : I → ℚ) (k : ℚ)
    (sep : (I → ℚ) → (I → ℚ) → Finset V) (s : State V I) (T W : ℕ) : Prop where
  query : RequestRegisters v k s.a s.b W
  price : ∀ E, Small W (lightest A v E)
  weight : Small W (respond A v k sep s.a s.b).2
  ratios : ∀ i, Small W ((respond A v k sep s.a s.b).2 / v i)
  updates : ∀ i, let H := column A v (respond A v k sep s.a s.b) i
                 Small W H ∧ Small W (1-H) ∧ Small W (H-target k) ∧
                 Small W (s.a i + (1-H)) ∧ Small W (s.b i + (H-target k)) ∧
                 Small W ((step A v k sep s).a i) ∧ Small W ((step A v k sep s).b i)
  output : Small W (scale T * (respond A v k sep s.a s.b).2)

set_option maxHeartbeats 900000 in
theorem step_bits (hv : ∀ i, Small d (v i)) (hk : Small d k)
    (hm : Fintype.card I ≤ m) (hj : j ≤ T)
    (A : I → Finset V) (sep : (I → ℚ) → (I → ℚ) → Finset V) :
    StepRegisters A v k sep (run A v k sep j) T (stepWidth d m T) := by
  let s := run A v k sep j
  have w := respond_bits hv hk A sep s.a s.b
  have hr : debt d (Fintype.card I) j ≤ debt d m T := by
    exact Nat.mul_le_mul hj (Nat.add_le_add_right (Nat.add_le_add_left hm _) _)
  refine ⟨request_registers hv hk hm hj A sep, fun E => (label_bits hv A E).mono ?_,
    w.mono ?_,fun i => (w.div (hv i)).mono ?_,fun i => ?_,
    scaled_weight_bits hv hk hm A sep s.a s.b T⟩
  · unfold stepWidth;omega
  · unfold stepWidth;omega
  · unfold stepWidth;omega
  · have h := col_bits hv hk A sep s.a s.b i
    have a := (small1 (b:=0)).sub h
    have b := h.sub (target_bits hk)
    have ha := (state_bits hv hk A sep j i).1.add a
    have hb := (state_bits hv hk A sep j i).2.add b
    exact ⟨h.mono (by unfold stepWidth;omega),a.mono (by unfold stepWidth;omega),
      b.mono (by unfold stepWidth;omega),ha.mono (by unfold stepWidth;omega),
      hb.mono (by unfold stepWidth;omega),ha.nonneg.mono (by unfold stepWidth;omega),
      hb.nonneg.mono (by unfold stepWidth;omega)⟩

/-!
The register model stores the two deficit vectors, the labels and an
incidence matrix. A read, write, scalar arithmetic operation, comparison,
selection or Boolean operation costs one instruction. Each sweep includes
the padded slots below. A row scan examines all n bit pairs by two reads,
AND and OR. Its cached hit bit is reused by the column update. The minimum
is a reduction over hit labels with a flag for the empty reduction. Repeated
labels require no additional storage. A separator call passes the two arrays
and returns an n-bit set. Its internal charge belongs to the separate oracle.

* Two total accumulators and their comparison consume 8 + 4m slots.
* Padding, the normalizer and the two queries consume 12 + 16m slots.
* The hit scan, label minimum and multiplication consume 4 + m(4n+6) slots.
* The two normalized increments, clipping and state writes consume 12 + 20m.
* Copying the atom, rescaling and appending consume 12 + 2n + 2m.

The second and third sweeps disappear on the zero branch. Both branches
record the same unscaled state as the solver and emit one scaled atom.
-/
def totalsCharge (m : ℕ) := 8 + 4*m
def requestCharge (m : ℕ) := 12 + 16*m
def responseCharge (n m : ℕ) := 4 + m*(4*n+6)
def projectCharge (m : ℕ) := 12 + 20*m
def appendCharge (n m : ℕ) := 12 + 2*n + 2*m

structure UpdateTrace (V I : Type) where
  next : State V I
  emit : Finset V × ℚ
  localOps : ℕ
  queries : ℕ

variable [Fintype V]

def measuredUpdate (T : ℕ) (A : I → Finset V) (v : I → ℚ) (k : ℚ)
    (sep : (I → ℚ) → (I → ℚ) → Finset V) (s : State V I) : UpdateTrace V I :=
  let m := Fintype.card I
  let n := Fintype.card V
  let p : (Finset V × ℚ) × ℕ × ℕ :=
    if target k * total s.b < total s.a then
      let r := request v k s.a s.b
      let E := sep r.1 r.2
      ((E, width m k * lightest A v E), requestCharge m + responseCharge n m, 1)
    else ((∅,0),0,0)
  let H := column A v p.1
  let z : State V I := ⟨fun i => max 0 (s.a i + (1-H i)),
    fun i => max 0 (s.b i + (H i-target k)),p.1::s.atoms⟩
  ⟨z,(p.1.1,scale T*p.1.2),
    totalsCharge m + p.2.1 + projectCharge m + appendCharge n m,p.2.2⟩

theorem update_cost (hn : Fintype.card V ≤ n) (hm : Fintype.card I ≤ m)
    (T : ℕ) (A : I → Finset V) (v : I → ℚ) (k : ℚ)
    (sep : (I → ℚ) → (I → ℚ) → Finset V) (s : State V I) :
    let y := measuredUpdate T A v k sep s
    let e := respond A v k sep s.a s.b
    y.next = step A v k sep s ∧ y.emit = (e.1,scale T*e.2) ∧
    y.localOps ≤ updateOps n m ∧ y.queries ≤ 1 := by
  have lim : totalsCharge (Fintype.card I) +
      (requestCharge (Fintype.card I) + responseCharge (Fintype.card V) (Fintype.card I)) +
      projectCharge (Fintype.card I) + appendCharge (Fintype.card V) (Fintype.card I) ≤
      updateOps n m := by
    refine le_trans ?_ (updateOps_mono hn hm)
    unfold totalsCharge requestCharge responseCharge projectCharge appendCharge updateOps
    exact le_of_eq (by ring)
  simp only [measuredUpdate,step,respond_eq]
  split
  · exact ⟨rfl,rfl,lim,le_rfl⟩
  · refine ⟨rfl,rfl,?_,Nat.zero_le _⟩
    change totalsCharge (Fintype.card I) + 0 + projectCharge (Fintype.card I) +
      appendCharge (Fintype.card V) (Fintype.card I) ≤ updateOps n m
    omega

theorem round_charge (hv : ∀ i, Small d (v i)) (hk : Small d k)
    (hn : Fintype.card V ≤ n) (hm : Fintype.card I ≤ m) (hj : j ≤ T)
    (A : I → Finset V) (sep : (I → ℚ) → (I → ℚ) → Finset V) :
    let s := run A v k sep j
    let y := measuredUpdate T A v k sep s
    y.next = run A v k sep (j+1) ∧
    StepRegisters A v k sep s T (stepWidth d m T) ∧
    Small (stepWidth d m T) y.emit.2 ∧ y.queries ≤ 1 ∧
    y.localOps ≤ updateOps n m ∧
    y.localOps * Coin.tariff (2 * stepWidth d m T) ≤ updateBits d n m T := by
  let s := run A v k sep j
  obtain ⟨e,f,u,h⟩ := update_cost hn hm T A v k sep s
  have hs := step_bits hv hk hm hj A sep
  refine ⟨e,hs,?_,h,u,Nat.mul_le_mul_right _ u⟩
  rw [f]
  exact hs.output

end Cube.Fit.Project

