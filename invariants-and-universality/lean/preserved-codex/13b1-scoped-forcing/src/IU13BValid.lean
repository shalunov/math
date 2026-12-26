import IU13BCode
import IU13BPoset
import IU13BLine

/-!
§13.B.1. A Borel presentation of the two-stage conditions and extension.
Unused slots, repeated entries, and the unused suffix of a stream are ignored.
Thus different real codes may present the same condition.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace IU13B.R

def Codes (p : R) (c : Code) : Prop :=
  c.2.1.1 = p.b.s.len ∧ (∀ n < p.b.s.len, c.2.1.2 n = p.b.s.pad n) ∧
  (∀ x y, p.a.val x = some y ↔ ∃ i, (c.1 i).1 = true ∧ (c.1 i).2 = (x,y)) ∧
  (∀ x, x ∈ p.b.H ↔ ∃ i, (c.2.2 i).1 = true ∧ (c.2.2 i).2 = x)

theorem exists_code (p : R) : ∃ c, p.Codes c := by
  obtain ⟨a, ha⟩ := enumerate_assignment p.a
  obtain ⟨b, hb⟩ := enumerate_countable (p.b.H : Set C) p.b.H.countable_toSet
  exact ⟨(a, (p.b.s.len, p.b.s.pad), b), rfl, fun _ _ => rfl, ha, hb⟩

def Graph (c : Code) (x y : C) : Prop :=
  ∃ i, (c.1 i).1 = true ∧ (c.1 i).2 = (x, y)

def Holds (c : Code) (x : C) : Prop :=
  ∃ i, (c.2.2 i).1 = true ∧ (c.2.2 i).2 = x

variable {c d : Code} {p q : R}

theorem Codes.graph (hp : p.Codes c) (x y : C) :
    p.a.val x = some y ↔ Graph c x y := hp.2.2.1 x y

theorem Codes.holds (hp : p.Codes c) (x : C) :
    x ∈ p.b.H ↔ Holds c x := hp.2.2.2 x

/-- Finiteness is a bound on first appearances, not on repetitions. -/
def Valid (c : Code) : Prop :=
  (∀ i j, (c.1 i).1 = true → (c.1 j).1 = true →
    (c.1 i).2.1 = (c.1 j).2.1 → (c.1 i).2.2 = (c.1 j).2.2) ∧
  (∀ x : {x : C // E x}, Graph c x (fun _ => false)) ∧
  (∀ i, (c.2.2 i).1 = true →
    ∃ j, (c.1 j).1 = true ∧ (c.1 j).2.1 = (c.2.2 i).2) ∧
  (∃ m : ℕ, ∀ i, (c.2.2 i).1 = true →
    ∃ j ≤ m, (c.2.2 j).1 = true ∧ (c.2.2 j).2 = (c.2.2 i).2)

theorem Codes.valid (hp : p.Codes c) : Valid c := by
  refine ⟨?_, fun x => (hp.graph _ _).mp (p.a.fixed x x.property), ?_, ?_⟩
  · intro i j hi hj he
    have h₁ := (hp.graph _ _).mpr ⟨i, hi, rfl⟩
    have h₂ := (hp.graph _ _).mpr ⟨j, hj, rfl⟩
    rw [he] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)
  · intro i hi
    have hx := (hp.holds _).mpr ⟨i, hi, rfl⟩
    obtain ⟨j, hj, he⟩ := (hp.graph _ _).mp (p.data hx)
    exact ⟨j, hj, congrArg Prod.fst he⟩
  · have he (x : p.b.H) := (hp.holds x).mp x.property
    unfold Holds at he
    choose f hf using he
    obtain ⟨m, hm⟩ := (Set.finite_range f).exists_le
    refine ⟨m, fun i hi => ?_⟩
    let x : p.b.H := ⟨(c.2.2 i).2, (hp.holds _).mpr ⟨i, hi, rfl⟩⟩
    exact ⟨f x, hm _ ⟨x, rfl⟩, hf x⟩

theorem Valid.functional (hc : Valid c) {x y z : C}
    (hy : Graph c x y) (hz : Graph c x z) : y = z := by
  obtain ⟨i, hi, ei⟩ := hy
  obtain ⟨j, hj, ej⟩ := hz
  have h := hc.1 i j hi hj
  rw [ei, ej] at h
  exact h rfl

theorem Valid.exists_codes (hc : Valid c) : ∃ p : R, p.Codes c := by
  let f (x : C) := if h : ∃ y, Graph c x y then some h.choose else none
  have read (x y : C) : f x = some y ↔ Graph c x y := by
    dsimp only [f]
    split
    · rename_i h
      exact ⟨fun e => (Option.some.inj e) ▸ h.choose_spec,
        fun hy => congrArg some (hc.functional h.choose_spec hy)⟩
    · rename_i h
      exact ⟨(fun e => nomatch e), fun hy => (h ⟨y, hy⟩).elim⟩
  have small : {x | f x ≠ none}.Countable := by
    refine (Set.countable_range (fun i => (c.1 i).2.1)).mono ?_
    intro x hx
    cases he : f x with
    | none => exact (hx he).elim
    | some y =>
      obtain ⟨i, _, hi⟩ := (read x y).mp he
      exact ⟨i, congrArg Prod.fst hi⟩
  let a : Assignment := ⟨f, small, fun x hx => (read _ _).mpr (hc.2.1 ⟨x, hx⟩)⟩
  have fin : {x | Holds c x}.Finite := by
    obtain ⟨m, hm⟩ := hc.2.2.2
    refine ((Set.finite_Iic m).image (fun i => (c.2.2 i).2)).subset ?_
    rintro x ⟨i, hi, rfl⟩
    obtain ⟨j, hj, _, he⟩ := hm i hi
    exact ⟨j, hj, he⟩
  let s : Stem := ⟨c.2.1.1, fun n _ => c.2.1.2 n⟩
  have ok (x : C) (hx : x ∈ fin.toFinset) : a.val x ≠ none := by
    obtain ⟨i, hi, rfl⟩ := fin.mem_toFinset.mp hx
    obtain ⟨j, hj, he⟩ := hc.2.2.1 i hi
    have ht := (read _ _).mpr ⟨j, hj, rfl⟩
    rw [he] at ht
    exact fun h => nomatch ht.symm.trans h
  exact ⟨⟨a, ⟨s, fin.toFinset⟩, ok⟩, rfl, fun n hn => (s.pad_eq n hn).symm,
    read, fun _ => fin.mem_toFinset⟩

theorem valid_iff (c : Code) : Valid c ↔ ∃ p : R, p.Codes c :=
  ⟨Valid.exists_codes, fun ⟨_, hp⟩ => hp.valid⟩

/-- The second code is the old condition. At every newly appended term
test every graph entry of the old assignment whose input was committed. -/
def ExtTest (c d : Code) : Prop :=
  (∀ i, (d.1 i).1 = true → Graph c (d.1 i).2.1 (d.1 i).2.2) ∧
  d.2.1.1 ≤ c.2.1.1 ∧
  (∀ i, (d.2.2 i).1 = true → Holds c (d.2.2 i).2) ∧
  (∀ n < d.2.1.1, c.2.1.2 n = d.2.1.2 n) ∧
  (∀ n ≥ d.2.1.1, n < c.2.1.1 → ∀ i, (d.1 i).1 = true →
    Holds d (d.1 i).2.1 → ∀ k < n, bits (c.2.1.2 n (d.1 i).2.1) k = (d.1 i).2.2 k)

theorem Codes.ext_iff (hp : p.Codes c) (hq : q.Codes d) :
    p.Ext q ↔ ExtTest c d := by
  unfold ExtTest
  rw [hp.1, hq.1]
  constructor
  · rintro ⟨he, hlen, hsub, hpad, hnew⟩
    refine ⟨fun i hi => (hp.graph _ _).mp (he _ _ ((hq.graph _ _).mpr ⟨i, hi, rfl⟩)),
      hlen, fun i hi => (hp.holds _).mp (hsub ((hq.holds _).mpr ⟨i, hi, rfl⟩)), ?_, ?_⟩
    · intro n hn
      rw [hp.2.1 n (hn.trans_le hlen), hq.2.1 n hn, hpad n hn]
    · intro n lo hi i hf hx k hk
      have heq := Assignment.total_eq ((hq.graph _ _).mpr ⟨i, hf, rfl⟩)
      rw [hp.2.1 n hi, hnew n lo hi _ ((hq.holds _).mpr hx) k hk, heq]
  · rintro ⟨he, hlen, hsub, hpad, hnew⟩
    refine ⟨?_, hlen, ?_, ?_, ?_⟩
    · intro x y h
      obtain ⟨i, hi, ei⟩ := (hq.graph x y).mp h
      have ht := he i hi
      rw [ei] at ht
      exact (hp.graph x y).mpr ht
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := (hq.holds _).mp hx
      exact (hp.holds _).mpr (hsub i hi)
    · intro n hn
      rw [← hp.2.1 n (hn.trans_le hlen), ← hq.2.1 n hn, hpad n hn]
    · intro n lo hi x hx k hk
      obtain ⟨i, hf, ei⟩ := (hq.graph _ _).mp (q.data hx)
      have ht := hnew n lo hi i hf
      rw [ei, hp.2.1 n hi] at ht
      exact ht ((hq.holds _).mp hx) k hk

section Measurability
variable {X : Type*} [MeasurableSpace X] {u v : X → C} {a : X → Code}

private theorem graph_measurable (ha : Measurable a) (hu : Measurable u)
    (hv : Measurable v) : Measurable (fun z => Graph (a z) (u z) (v z)) := by
  refine Measurable.exists fun i => ?_
  have hi := (measurable_pi_apply i).comp ha.fst
  exact (hi.fst.eq_const true).and (hi.snd.eq (hu.prodMk hv))

private theorem holds_measurable (ha : Measurable a) (hu : Measurable u) :
    Measurable (fun z => Holds (a z) (u z)) := by
  refine Measurable.exists fun i => ?_
  have hi := (measurable_pi_apply i).comp ha.snd.snd
  exact (hi.fst.eq_const true).and (hi.snd.eq hu)

theorem valid_measurable : Measurable Valid := by
  have ha : Measurable (fun c : Code => c) := measurable_id
  have gslot (i : ℕ) := (measurable_pi_apply i).comp ha.fst
  have hslot (i : ℕ) := (measurable_pi_apply i).comp ha.snd.snd
  have : Countable {x : C // E x} := Line.E_countable.to_subtype
  unfold Valid
  refine Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_))
  · refine Measurable.forall fun i => Measurable.forall fun j => ?_
    exact Measurable.imp ((gslot i).fst.eq_const true) (Measurable.imp
      ((gslot j).fst.eq_const true) (Measurable.imp ((gslot i).snd.fst.eq (gslot j).snd.fst)
        ((gslot i).snd.snd.eq (gslot j).snd.snd)))
  · exact Measurable.forall fun _ => graph_measurable ha measurable_const measurable_const
  · exact Measurable.forall fun i => Measurable.imp ((hslot i).fst.eq_const true)
      (Measurable.exists fun j => ((gslot j).fst.eq_const true).and
        ((gslot j).snd.fst.eq (hslot i).snd))
  · exact Measurable.exists fun _ => Measurable.forall fun i =>
      Measurable.imp ((hslot i).fst.eq_const true) (Measurable.exists fun j =>
        measurable_const.and (((hslot j).fst.eq_const true).and ((hslot j).snd.eq (hslot i).snd)))

theorem extTest_measurable : Measurable (fun z : Code × Code => ExtTest z.1 z.2) := by
  have hp : Measurable (fun z : Code × Code => z.1) := measurable_fst
  have hq : Measurable (fun z : Code × Code => z.2) := measurable_snd
  have gslot (i : ℕ) := (measurable_pi_apply i).comp hq.fst
  have hslot (i : ℕ) := (measurable_pi_apply i).comp hq.snd.snd
  unfold ExtTest
  refine Measurable.and ?_ (Measurable.and (hq.snd.fst.fst.le' hp.snd.fst.fst)
    (Measurable.and ?_ (Measurable.and ?_ ?_)))
  · exact Measurable.forall fun i => Measurable.imp ((gslot i).fst.eq_const true)
      (graph_measurable hp (gslot i).snd.fst (gslot i).snd.snd)
  · exact Measurable.forall fun i => Measurable.imp ((hslot i).fst.eq_const true)
      (holds_measurable hp (hslot i).snd)
  · exact Measurable.forall fun n => Measurable.imp (measurable_const.lt hq.snd.fst.fst)
      (((measurable_pi_apply n).comp hp.snd.fst.snd).eq
        ((measurable_pi_apply n).comp hq.snd.fst.snd))
  · refine Measurable.forall fun n => Measurable.imp (hq.snd.fst.fst.le' measurable_const)
      (Measurable.imp (measurable_const.lt hp.snd.fst.fst) (Measurable.forall fun i =>
      Measurable.imp ((gslot i).fst.eq_const true)
        (Measurable.imp (holds_measurable hq (gslot i).snd.fst)
          (Measurable.forall fun k => Measurable.imp measurable_const ?_))))
    have hx := hp.snd.fst.snd.prodMk (gslot i).snd.fst
    exact ((measurable_of_countable (fun v : Fin (2^n) => bits v k)).comp
      ((eval_continuous n).measurable.comp hx)).eq ((measurable_pi_apply k).comp (gslot i).snd.snd)

end Measurability

private theorem same_stem {s t : Stem} (he : s.len = t.len)
    (hr : ∀ n < s.len, s.pad n = t.pad n) : s = t := by
  rcases s with ⟨m, a⟩
  rcases t with ⟨n, b⟩
  change m = n at he
  subst n
  have heq : a = b := by
    funext i hi
    exact ((Stem.mk m a).pad_eq i hi).symm.trans
      ((hr i hi).trans ((Stem.mk m b).pad_eq i hi))
  exact congrArg (Stem.mk m) heq

private theorem same_data (ha : p.a.val = q.a.val) (hs : p.b.s = q.b.s)
    (hh : p.b.H = q.b.H) : p = q := by
  rcases p with ⟨⟨a, _, _⟩, ⟨s, H⟩, _⟩
  rcases q with ⟨⟨b, _, _⟩, ⟨t, J⟩, _⟩
  change a = b at ha
  change s = t at hs
  change H = J at hh
  subst b t J
  rfl

theorem Codes.unique (hp : p.Codes c) (hq : q.Codes c) : p = q := by
  have hl := hp.1.symm.trans hq.1
  refine same_data (funext fun x => Option.ext fun y =>
    (hp.graph x y).trans (hq.graph x y).symm) (same_stem hl ?_)
      (Finset.ext fun x => (hp.holds x).trans (hq.holds x).symm)
  exact fun n hn => (hp.2.1 n hn).symm.trans (hq.2.1 n (hl ▸ hn))

theorem codes_measurable : MeasurableSet {c : Code | ∃ p : R, p.Codes c} :=
  valid_measurable.setOf.congr (Set.ext fun c => valid_iff c)

theorem order_iff (c d : Code) :
    (∃ p q : R, p.Codes c ∧ q.Codes d ∧ p.Ext q) ↔
      Valid c ∧ Valid d ∧ ExtTest c d := by
  constructor
  · rintro ⟨p, q, hp, hq, he⟩
    exact ⟨hp.valid, hq.valid, (hp.ext_iff hq).mp he⟩
  · rintro ⟨hc, hd, he⟩
    obtain ⟨p, hp⟩ := hc.exists_codes
    obtain ⟨q, hq⟩ := hd.exists_codes
    exact ⟨p, q, hp, hq, (hp.ext_iff hq).mpr he⟩

theorem order_measurable :
    MeasurableSet {z : Code × Code | ∃ p q : R, p.Codes z.1 ∧ q.Codes z.2 ∧ p.Ext q} := by
  have hv : Measurable (fun z : Code × Code => Valid z.1 ∧ Valid z.2 ∧ ExtTest z.1 z.2) :=
    (valid_measurable.comp measurable_fst).and
      ((valid_measurable.comp measurable_snd).and extTest_measurable)
  exact hv.setOf.congr (Set.ext fun z => (order_iff z.1 z.2).symm)

/-- The real presentation of the domain and order, with invalid codes excluded. -/
def realDomain : Set C := {x | ∃ p : R, p.Codes (codeEquiv.symm x)}
def realOrder : Set (C × C) :=
  {z | ∃ p q : R, p.Codes (codeEquiv.symm z.1) ∧ q.Codes (codeEquiv.symm z.2) ∧ p.Ext q}

theorem realDomain_measurable : MeasurableSet realDomain :=
  codes_measurable.preimage codeEquiv.symm.measurable

theorem realOrder_measurable : MeasurableSet realOrder :=
  order_measurable.preimage (codeEquiv.symm.prodCongr codeEquiv.symm).measurable

theorem realDomain_standardBorel : StandardBorelSpace realDomain :=
  realDomain_measurable.standardBorel

def decode (x : realDomain) : R := Classical.choose x.property

theorem decode_codes (x : realDomain) : (decode x).Codes (codeEquiv.symm x.val) :=
  Classical.choose_spec x.property

theorem decode_surjective : Function.Surjective decode := by
  intro p
  obtain ⟨c, hc⟩ := p.exists_code
  have hr : p.Codes (codeEquiv.symm (codeEquiv c)) := by
    rw [codeEquiv.symm_apply_apply]
    exact hc
  let x : realDomain := ⟨codeEquiv c, p, hr⟩
  exact ⟨x, (decode_codes x).unique hr⟩

theorem decode_ext_iff (x y : realDomain) :
    (decode x).Ext (decode y) ↔ (x.val, y.val) ∈ realOrder := by
  constructor
  · exact fun he => ⟨_, _, decode_codes x, decode_codes y, he⟩
  · rintro ⟨p, q, hp, hq, he⟩
    rw [(decode_codes x).unique hp, (decode_codes y).unique hq]
    exact he

theorem decode_ext_measurable :
    MeasurableSet {z : realDomain × realDomain | (decode z.1).Ext (decode z.2)} := by
  have hm : Measurable (fun z : realDomain × realDomain => (z.1.val, z.2.val)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd)
  exact (realOrder_measurable.preimage hm).congr (Set.ext fun z => (decode_ext_iff z.1 z.2).symm)

end IU13B.R
