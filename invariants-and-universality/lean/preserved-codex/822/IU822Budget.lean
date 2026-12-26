import IU822Limits

/-!
An internal summable sequence of positive rational costs for the measure game.
Use costs 1 / (d (i+1) (i+2)) when 1/d lies in the measure cut of the
prescribed Borel set. The first i costs have sum i / (d (i+1)).
-/

namespace IU822Internal
open FirstOrder FirstOrder.Language Code DiagProb JoinProof IU822Internal.Maximal
universe u
variable {M : Type u} [L.Structure M]

namespace Budget

noncomputable section

/-- Convenient notation for the model's own natural numbers. -/
structure Num (h : M ⊨ zf) where
  val : M
  ok : nat val

variable {h : M ⊨ zf}

namespace Num

theorem ext {a b : Num h} (he : a.val = b.val) : a = b := by
  cases a
  cases b
  cases he
  rfl

instance : Zero (Num h) :=
  ⟨⟨(zf_empty h).choose, zero.nat h (zf_empty h).choose_spec⟩⟩

theorem is_zero (h : M ⊨ zf) : zero (0 : Num h).val := (zf_empty h).choose_spec

def next (i : Num h) : Num h :=
  ⟨(zf_succ h i.val).choose, nat.succ h i.ok (zf_succ h i.val).choose_spec⟩

theorem is_next (i : Num h) : succ i.val i.next.val := (zf_succ h i.val).choose_spec

instance : One (Num h) := ⟨next 0⟩
instance : Add (Num h) :=
  ⟨fun a b => ⟨(zf_add h a.ok b.ok).choose, (zf_add h a.ok b.ok).choose_spec.nat.2.2⟩⟩
instance : Mul (Num h) :=
  ⟨fun a b => ⟨(zf_mul h a.ok b.ok).choose, (zf_mul h a.ok b.ok).choose_spec.nat.2.2⟩⟩

theorem adds (a b : Num h) : add a.val b.val (a + b).val :=
  (zf_add h a.ok b.ok).choose_spec

theorem muls (a b : Num h) : mul a.val b.val (a * b).val :=
  (zf_mul h a.ok b.ok).choose_spec

theorem add_z (a : Num h) : a + 0 = a :=
  ext (zf_add_unique h (adds _ _) (zf_add_zero h a.ok (is_zero h)))

theorem z_add (a : Num h) : 0 + a = a :=
  ext (zf_add_unique h (adds _ _) (Maximal.zero_add h (is_zero h) a.ok))

theorem mul_z (a : Num h) : a * 0 = 0 :=
  ext (zf_mul_unique h (muls _ _) (zf_mul_zero h a.ok (is_zero h)))

theorem z_mul (a : Num h) : 0 * a = 0 :=
  ext (zf_mul_unique h (muls _ _) (Maximal.zero_mul h (is_zero h) a.ok))

theorem add_next (a b : Num h) : a + b.next = (a + b).next :=
  ext (zf_add_unique h (adds _ _) (zf_add_succ h (adds _ _) b.is_next (a+b).is_next))

theorem next_add (a b : Num h) : a.next + b = (a + b).next :=
  ext (zf_succ_unique h (succ_left h a.is_next (adds a b) (adds a.next b)) (a+b).is_next)

theorem mul_next (a b : Num h) : a * b.next = a * b + a :=
  ext (zf_mul_unique h (muls _ _) (zf_mul_succ h (muls a b) b.is_next (adds (a*b) a)))

/-- A polynomial in the induction variable and two parameters has an
object-language graph. This permits internal induction on its equations. -/
def Expr (a b : Num h) (f : Num h → Num h) : Prop :=
  ∃ R : M → M → M → M → Prop,
    (∀ {α : Type} (A B x y : α), Expressible (M := M) (fun v => R (v A) (v B) (v x) (v y))) ∧
    ∀ i : Num h, ∀ y : M, R a.val b.val i.val y ↔ y = (f i).val

theorem first (a b : Num h) : Expr a b (fun _ => a) :=
  ⟨fun a _ _ y => y = a, fun A _ _ y => deq y A, fun _ _ => Iff.rfl⟩

theorem second (a b : Num h) : Expr a b (fun _ => b) :=
  ⟨fun _ b _ y => y = b, fun _ B _ y => deq y B, fun _ _ => Iff.rfl⟩

theorem arg (a b : Num h) : Expr a b (fun x => x) :=
  ⟨fun _ _ x y => y = x, fun _ _ x y => deq y x, fun _ _ => Iff.rfl⟩

theorem Expr.op {a b : Num h} {f g : Num h → Num h} (hf : Expr a b f) (hg : Expr a b g)
    (t : Num h → Num h → Num h) (T : M → M → M → Prop)
    (ht : ∀ {α : Type} (x y z : α), Expressible (M := M) (fun v => T (v x) (v y) (v z)))
    (he : ∀ x y : Num h, ∀ z, T x.val y.val z ↔ z = (t x y).val) :
    Expr a b (fun x => t (f x) (g x)) := by
  obtain ⟨R, hr, hr'⟩ := hf
  obtain ⟨S, hs, hs'⟩ := hg
  refine ⟨fun a b i z => ∃ x y, R a b i x ∧ S a b i y ∧ T x y z, ?_, ?_⟩
  · intro α A B i z
    exact dex (dex (dand (hr (.inl (.inl A)) (.inl (.inl B)) (.inl (.inl i)) (.inl (.inr ())))
      (dand (hs (.inl (.inl A)) (.inl (.inl B)) (.inl (.inl i)) (.inr ()))
        (ht (.inl (.inr ())) (.inr ()) (.inl (.inl z))))))
  · intro i z
    constructor
    · rintro ⟨x, y, hx, hy, hz⟩
      rw [(hr' i x).mp hx, (hs' i y).mp hy] at hz
      exact (he _ _ _).mp hz
    · intro hz
      exact ⟨_, _, (hr' _ _).mpr rfl, (hs' _ _).mpr rfl, (he _ _ _).mpr hz⟩

theorem Expr.plus {a b : Num h} {f g : Num h → Num h} (hf : Expr a b f) (hg : Expr a b g) :
    Expr a b (fun x => f x + g x) :=
  hf.op hg (· + ·) add dadd (fun x y _ =>
    ⟨fun hu => zf_add_unique h hu (adds x y), fun he => he.symm ▸ adds x y⟩)

theorem Expr.times {a b : Num h} {f g : Num h → Num h} (hf : Expr a b f) (hg : Expr a b g) :
    Expr a b (fun x => f x * g x) :=
  hf.op hg (· * ·) mul dmul (fun x y _ =>
    ⟨fun hu => zf_mul_unique h hu (muls x y), fun he => he.symm ▸ muls x y⟩)

theorem by_induction {a b : Num h} {f g : Num h → Num h} (hf : Expr a b f) (hg : Expr a b g)
    (hz : f 0 = g 0) (hs : ∀ i, f i = g i → f i.next = g i.next) (i : Num h) :
    f i = g i := by
  obtain ⟨R, hr, hr'⟩ := hf
  obtain ⟨S, ht, ht'⟩ := hg
  let P : Set M := {x | ∃ y, R a.val b.val x y ∧ S a.val b.val x y}
  have hd : (Set.univ : Set M).Definable₁ L P :=
    parameters (M := M) (n := 2) (k := 1) (dex (dand
      (hr (α := (Fin 2 ⊕ Fin 1) ⊕ Unit) (.inl (.inl 0)) (.inl (.inl 1)) (.inl (.inr 0)) (.inr ()))
      (ht (α := (Fin 2 ⊕ Fin 1) ⊕ Unit) (.inl (.inl 0)) (.inl (.inl 1)) (.inl (.inr 0)) (.inr ())))) ![a.val, b.val]
  have he : ∀ x : Num h, x.val ∈ P ↔ f x = g x := by
    intro x
    constructor
    · rintro ⟨y, hy, hy'⟩
      exact ext (((hr' x y).mp hy).symm.trans ((ht' x y).mp hy'))
    · intro hx
      exact ⟨_, (hr' x _).mpr rfl, (ht' x _).mpr (congrArg val hx)⟩
  refine (he i).mp (zf_induction h hd ?_ ?_ i.val i.ok)
  · intro z hez
    exact zf_zero_unique h (is_zero h) hez ▸ (he 0).mpr hz
  · intro x y hx ih hxy
    let j : Num h := ⟨x, hx⟩
    exact zf_succ_unique h j.is_next hxy ▸ (he j.next).mpr (hs j ((he j).mp ih))


theorem acomm (a b : Num h) : a + b = b + a := by
  refine by_induction ((first a a).plus (arg a a)) ((arg a a).plus (first a a)) ?_ ?_ b
  · exact (add_z a).trans (z_add a).symm
  · intro i ih
    exact (add_next a i).trans ((congrArg next ih).trans (next_add i a).symm)

theorem aassoc (a b c : Num h) : a + b + c = a + (b + c) := by
  refine by_induction (((first a b).plus (second a b)).plus (arg a b))
    ((first a b).plus ((second a b).plus (arg a b))) ?_ ?_ c
  · rw [add_z, add_z]
  · intro i ih
    rw [add_next, add_next, add_next, ih]

theorem mone (a : Num h) : a * 1 = a := by
  change a * (0 : Num h).next = a
  rw [mul_next, mul_z, z_add]

theorem onem (a : Num h) : 1 * a = a := by
  refine by_induction ((first 1 1).times (arg 1 1)) (arg 1 1) (mul_z 1) ?_ a
  intro i ih
  rw [mul_next, ih]
  exact (add_next i 0).trans (congrArg next (add_z i))

theorem distrib (a b c : Num h) : (a + b) * c = a * c + b * c := by
  refine by_induction (((first a b).plus (second a b)).times (arg a b))
    (((first a b).times (arg a b)).plus ((second a b).times (arg a b))) ?_ ?_ c
  · rw [mul_z, mul_z, mul_z, add_z]
  · intro i ih
    rw [mul_next, mul_next, mul_next, ih, aassoc, aassoc, ← aassoc (b * i), acomm (b * i) a,
      aassoc]

theorem next_mul (a b : Num h) : a.next * b = a * b + b := by
  have he : a + 1 = a.next := (add_next a 0).trans (congrArg next (add_z a))
  rw [← he, distrib, onem]

theorem mcomm (a b : Num h) : a * b = b * a := by
  refine by_induction ((first a a).times (arg a a)) ((arg a a).times (first a a)) ?_ ?_ b
  · exact (mul_z a).trans (z_mul a).symm
  · intro i ih
    rw [mul_next, next_mul, ih]

theorem ldistrib (a b c : Num h) : a * (b + c) = a * b + a * c := by
  rw [mcomm, distrib, mcomm b, mcomm c]

theorem massoc (a b c : Num h) : a * b * c = a * (b * c) := by
  refine by_induction (((first a b).times (second a b)).times (arg a b))
    ((first a b).times ((second a b).times (arg a b))) ?_ ?_ c
  · rw [mul_z, mul_z, mul_z]
  · intro i ih
    rw [mul_next, mul_next, ldistrib, ih]

instance : CommSemiring (Num h) where
  add_assoc := aassoc
  add_comm := acomm
  add_zero := add_z
  zero_add := z_add
  nsmul := nsmulRec
  mul_assoc := massoc
  mul_comm := mcomm
  one_mul := onem
  mul_one := mone
  zero_mul := z_mul
  mul_zero := mul_z
  left_distrib := ldistrib
  right_distrib := distrib

instance : LinearOrder (Num h) where
  le a b := leN a.val b.val
  lt a b := mem a.val b.val
  le_refl _ := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with hab | hab
    · exact Or.inl (leN.subset h c.ok hbc a.val hab)
    · exact ext hab ▸ hbc
  le_antisymm a b hab hba := by
    rcases hab with hab | hab
    · rcases hba with hba | hba
      · exact (zf_no_cycle h hab hba).elim
      · exact ext hba.symm
    · exact ext hab
  lt_iff_le_not_ge a b := by
    constructor
    · exact fun he => ⟨Or.inl he, fun hm => zf_no_mem_self h a.val
        (leN.subset h a.ok hm a.val he)⟩
    · rintro ⟨he | he, hn⟩
      · exact he
      · exact (hn (Or.inr he.symm)).elim
  le_total a b := (comparable h a.ok b.ok).elim Or.inl (fun hm => Or.inr (Or.inl hm))
  toDecidableLE _ _ := Classical.propDecidable _

theorem nonneg (a : Num h) : 0 ≤ a := Maximal.zero_le h (is_zero h) a.ok

theorem less_next (a : Num h) : a < a.next := a.is_next.self

theorem npos (a : Num h) : 0 < a.next := lt_of_le_of_lt a.nonneg a.less_next

theorem nz {a : Num h} (ha : 0 < a) : ¬zero a.val := fun hz => hz (0 : Num h).val ha

theorem pos {a : Num h} (ha : ¬zero a.val) : 0 < a :=
  lt_of_le_of_ne a.nonneg (fun e => ha (e ▸ is_zero h))

theorem succ_one (a : Num h) : a + 1 = a.next :=
  (add_next a 0).trans (congrArg next (add_z a))



def diffExists (a i : M) : Prop := mem a i → ∃ j, ¬zero j ∧ add a j i

private theorem ddiffExists {α : Type} (a i : α) :
    Expressible (M := M) (fun valuation => diffExists (valuation a) (valuation i)) :=
  (dimp (dmem a i) (dex (dand (dnot (dzero (.inr ()))) (dadd (.inl a) (.inr ()) (.inl i)))))


theorem delta {a b : Num h} (ha : a < b) : ∃ c : Num h, 0 < c ∧ a + c = b := by
  have hd : (Set.univ : Set M).Definable₁ L {i | diffExists a.val i} :=
    parameters (M := M) (n := 1) (k := 1)
      (ddiffExists (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![a.val]
  have he : diffExists a.val b.val := by
    refine zf_induction h hd ?_ ?_ b.val b.ok
    · exact fun i hz hm => (hz _ hm).elim
    · intro i j _ ih hs hm
      rcases (hs _).mp hm with hm | hm
      · obtain ⟨k, _, hk⟩ := ih hm
        obtain ⟨l, hl⟩ := zf_succ h k
        exact ⟨l, fun hz => hz k hl.self, zf_add_succ h hk hl hs⟩
      · have hs' : succ a.val j := hm.symm ▸ hs
        exact ⟨(1 : Num h).val, nz (0 : Num h).npos,
          zf_add_succ h (zf_add_zero h a.ok (is_zero h)) (0 : Num h).is_next hs'⟩
  obtain ⟨k, hk, hadd⟩ := he ha
  exact ⟨⟨k, hadd.nat.2.1⟩, pos hk, ext (zf_add_unique h (adds _ _) hadd)⟩

theorem inc {b : Num h} (a : Num h) (hb : 0 < b) : a < a + b :=
  sum_strict h (adds a b) (nz hb)

theorem incMul {a b : Num h} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  lt_of_lt_of_le hb (show b ≤ a * b from mul_lower h (nz ha) (muls a b))

theorem incMulLeft {a b c : Num h} (hc : 0 < c) (hab : a < b) : c * a < c * b := by
  obtain ⟨d, hd, rfl⟩ := delta hab
  rw [mul_add]
  exact inc _ (incMul hc hd)

instance : IsStrictOrderedRing (Num h) where
  add_le_add_left a b hab c := sum_mono h hab (adds a c) (adds b c)
  le_of_add_le_add_left a b c ha := by
    by_contra hne
    obtain ⟨d, hd, rfl⟩ := delta (lt_of_not_ge hne)
    rw [← add_assoc] at ha
    exact (not_lt_of_ge ha) (inc _ hd)
  zero_le_one := (1 : Num h).nonneg
  exists_pair_ne := ⟨0, 1, ne_of_lt (0 : Num h).less_next⟩
  mul_lt_mul_of_pos_left := fun _ hc _ _ hab => incMulLeft hc hab
  mul_lt_mul_of_pos_right := by
    intro c hc a b hab
    rw [mul_comm a, mul_comm b]
    exact incMulLeft hc hab

theorem ratio {a b c d : Num h} : ratioLT a.val b.val c.val d.val ↔ a * d < c * b := by
  constructor
  · rintro ⟨s, t, hs, ht, hlt⟩
    rw [zf_mul_unique h hs (muls a d), zf_mul_unique h ht (muls c b)] at hlt
    exact hlt
  · exact fun hlt => ⟨_, _, muls a d, muls c b, hlt⟩

theorem frac (a : Num h) {b : Num h} (hb : 0 < b) : fraction a.val b.val :=
  ⟨a.ok, b.ok, nz hb⟩

theorem transposed {a b c d e f : Num h}
    (hd : 0 < d) (hb : 0 < b) (hf : 0 < f)
    (h1 : a * d < c * b) (h2 : c * f ≤ e * d) : a * f < e * b := by
  apply (mul_lt_mul_iff_left₀ hd).mp
  calc
    a * f * d = a * d * f := by ac_rfl
    _ < c * b * f := mul_lt_mul_of_pos_right h1 hf
    _ = c * f * b := by ac_rfl
    _ ≤ e * d * b := mul_le_mul_of_nonneg_right h2 hb.le
    _ = e * b * d := by ac_rfl

end Num
end



/-- Internal set of all rational lower approximations to 1/d. -/
def recipItem (d p : M) : Prop :=
  ∃ a b x, orderedPair p a b ∧ fraction a b ∧ mul a d x ∧ mem x b

private theorem drecipItem {α : Type} (d p : α) :
    Expressible (M := M) (fun valuation => recipItem (valuation d) (valuation p)) :=
  (dex (dex (dex (dand (dorderedPair (.inl (.inl (.inl p))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dfraction (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dmul (.inl (.inl (.inr ()))) (.inl (.inl (.inl d))) (.inr ())) (dmem (.inr ()) (.inl (.inr ())))))))))


theorem recip_cut {h : M ⊨ zf} {d : Num h} (hd : 0 < d) :
    ∃ v, rationalValue v (1 : Num h).val d.val ∧ ¬zero v := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨P, hP⟩ := zf_productBound h w w
  have hdef : (Set.univ : Set M).Definable₁ L {p | recipItem d.val p} :=
    parameters (M := M) (n := 1) (k := 1)
      (drecipItem (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![d.val]
  obtain ⟨v, hv⟩ := zf_separation h P hdef
  have hc : ∀ a b : Num h, 0 < b → (app v a.val b.val ↔ a * d < b) := by
    intro a b hb
    constructor
    · rintro ⟨p, hab, hp⟩
      obtain ⟨_, x, y, z, hxy, _, hm, hlt⟩ := (hv p).mp hp
      obtain ⟨ex, ey⟩ := IU822Internal.orderedPair_inj hxy hab
      subst x y
      rw [zf_mul_unique h hm (Num.muls a d)] at hlt
      exact hlt
    · intro hlt
      obtain ⟨p, hab⟩ := zf_orderedPair h a.val b.val
      have hp := hP p _ _ ((hw.mem_iff _).mpr a.ok) ((hw.mem_iff _).mpr b.ok) hab
      exact ⟨p, hab, (hv p).mpr ⟨hp, _, _, _, hab, Num.frac a hb, Num.muls a d, hlt⟩⟩
  refine ⟨v, ⟨⟨?_, ?_⟩, Num.frac 1 hd, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨_, x, y, z, hxy, hf, hm, hlt⟩ := (hv p).mp hp
    let a : Num h := ⟨x, hf.1⟩
    let b : Num h := ⟨y, hf.2.1⟩
    have hab : a * d < b := by
      rw [zf_mul_unique h hm (Num.muls a d)] at hlt
      exact hlt
    have ha : a ≤ d * a := mul_lower h (Num.nz hd) (Num.muls d a)
    rw [mul_comm] at ha
    exact ⟨x, y, hxy, hf, lt_of_le_of_lt ha hab⟩
  · intro x y hf
    let a : Num h := ⟨x, hf.1⟩
    let b : Num h := ⟨y, hf.2.1⟩
    have hb : 0 < b := Num.pos hf.2.2
    refine (hc a b hb).trans ⟨?_, ?_⟩
    · intro hab
      have hs := add_pos hb hd
      refine ⟨_, _, Num.frac (a+1) hs, (hc _ _ hs).mpr ?_, (Num.ratio (a := a) (b := b) (c := a + 1) (d := b + d)).mpr ?_⟩
      · rw [add_mul, one_mul]
        exact add_lt_add_left hab d
      · rw [mul_add, add_mul, one_mul]
        exact add_lt_add_right hab (a * b)
    · rintro ⟨s, t, hst, hvst, hlt⟩
      let c : Num h := ⟨s, hst.1⟩
      let e : Num h := ⟨t, hst.2.1⟩
      have he : 0 < e := Num.pos hst.2.2
      have hc' := (hc c e he).mp hvst
      have hl : a * e < c * b := Num.ratio.mp hlt
      have hk : c * d ≤ 1 * e := by rw [one_mul]; exact hc'.le
      rw [← one_mul b]
      exact Num.transposed he hb hd hl hk
  · intro x y hf
    let a : Num h := ⟨x, hf.1⟩
    let b : Num h := ⟨y, hf.2.1⟩
    have he : ratioLT x y (1 : Num h).val d.val ↔ a * d < 1 * b := Num.ratio (a := a) (b := b) (c := 1) (d := d)
    rw [he, one_mul]
    exact hc a b (Num.pos hf.2.2)
  · have hlt : (0 : Num h) * d < 1 := by rw [Num.z_mul]; exact zero_lt_one
    obtain ⟨p, _, hp⟩ := (hc 0 1 zero_lt_one).mpr hlt
    exact fun hz => hz p hp

theorem rational_unique (h : M ⊨ zf) {a b v w : M} (hv : rationalValue v a b)
    (hw : rationalValue w a b) : v = w := by
  have hvw := cut_sub h hv.1 (w := w) (fun x y ha =>
    (hw.2.2 x y (app_fraction hv.1 ha).1).mpr ((hv.2.2 x y (app_fraction hv.1 ha).1).mp ha))
  have hwv := cut_sub h hw.1 (w := v) (fun x y ha =>
    (hv.2.2 x y (app_fraction hw.1 ha).1).mpr ((hw.2.2 x y (app_fraction hw.1 ha).1).mp ha))
  exact zf_extensionality h v w (fun p => ⟨hvw p, hwv p⟩)



def costAt (d o i v : M) : Prop :=
  ∃ j k s t, succ i j ∧ succ j k ∧ mul d j s ∧ mul s k t ∧ rationalValue v o t

def costGraph (d o i p : M) : Prop := ∃ v, orderedPair p i v ∧ costAt d o i v

def bound (d i v : M) : Prop :=
  ∀ a b, fraction a b → app v a b →
    ∃ j s, succ i j ∧ mul d j s ∧ ratioLT a b i s

private theorem dcostAt {α : Type} (d o i v : α) :
    Expressible (M := M) (fun valuation => costAt (valuation d) (valuation o) (valuation i) (valuation v)) :=
  (dex (dex (dex (dex (dand (dsucc (.inl (.inl (.inl (.inl i)))) (.inl (.inl (.inl (.inr ()))))) (dand (dsucc (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dmul (.inl (.inl (.inl (.inl d)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (dand (dmul (.inl (.inr ())) (.inl (.inl (.inr ()))) (.inr ())) (drationalValue (.inl (.inl (.inl (.inl v)))) (.inl (.inl (.inl (.inl o)))) (.inr ()))))))))))


private theorem dcostGraph {α : Type} (d o i p : α) :
    Expressible (M := M) (fun valuation => costGraph (valuation d) (valuation o) (valuation i) (valuation p)) :=
  (dex (dand (dorderedPair (.inl p) (.inl i) (.inr ())) (dcostAt (.inl d) (.inl o) (.inl i) (.inr ()))))


private theorem dbound {α : Type} (d i v : α) :
    Expressible (M := M) (fun valuation => bound (valuation d) (valuation i) (valuation v)) :=
  (dall (dall (dimp (dfraction (.inl (.inr ())) (.inr ())) (dimp (dapp (.inl (.inl v)) (.inl (.inr ())) (.inr ())) (dex (dex (dand (dsucc (.inl (.inl (.inl (.inl i)))) (.inl (.inr ()))) (dand (dmul (.inl (.inl (.inl (.inl d)))) (.inl (.inr ())) (.inr ())) (dratioLT (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inl i)))) (.inr ()))))))))))



variable {h : M ⊨ zf}

theorem cost_iff (d i : Num h) (v : M) :
    costAt d.val (1 : Num h).val i.val v ↔
      rationalValue v (1 : Num h).val (d * i.next * i.next.next).val := by
  constructor
  · rintro ⟨j, k, s, t, hj, hk, hs, ht, hv⟩
    rw [zf_succ_unique h hj i.is_next] at hk hs
    rw [zf_succ_unique h hk i.next.is_next, zf_mul_unique h hs (Num.muls d i.next)] at ht
    rw [zf_mul_unique h ht (Num.muls (d * i.next) i.next.next)] at hv
    exact hv
  · exact fun hv => ⟨_, _, _, _, i.is_next, i.next.is_next, Num.muls d i.next,
      Num.muls _ _, hv⟩

theorem costs {d : Num h} (hd : 0 < d) :
    ∃ β D, sequenceIn β D ∧ ∀ i : Num h, ∀ v, app β i.val v →
      rationalValue v (1 : Num h).val (d * i.next * i.next.next).val ∧ ¬zero v := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨P, hP⟩ := zf_productBound h w w
  obtain ⟨D, hD⟩ := zf_power h P
  have hf : (Set.univ : Set M).Definable₂ L {q | costGraph d.val (1 : Num h).val q.1 q.2} :=
    parameters (M := M) (n := 2) (k := 2)
      (dcostGraph (α := Fin 2 ⊕ Fin 2) (.inl 0) (.inl 1) (.inr 0) (.inr 1))
      ![d.val, (1 : Num h).val]
  have ht : ∀ x, mem x w → ∃! v, costAt d.val (1 : Num h).val x v := by
    intro x hx
    let i : Num h := ⟨x, (hw.mem_iff _).mp hx⟩
    obtain ⟨v, hv, _⟩ := recip_cut (mul_pos (mul_pos hd i.npos) i.next.npos)
    exact ⟨v, (cost_iff d i _).mpr hv,
      fun y hy => rational_unique h ((cost_iff d i _).mp hy) hv⟩
  have hc : ∀ x v, mem x w → costAt d.val (1 : Num h).val x v → mem v D := by
    intro x v _ hv
    obtain ⟨_, _, _, _, _, _, _, _, hv'⟩ := hv
    apply (hD v).mpr
    intro p hp
    obtain ⟨a, b, hab, hf', _⟩ := hv'.1.1 p hp
    exact hP _ a b ((hw.mem_iff _).mpr hf'.1) ((hw.mem_iff _).mpr hf'.2.1) hab
  obtain ⟨β, hg, he⟩ := CodeChoice.replaceGraph h w D (costAt d.val (1 : Num h).val) hf ht hc
  refine ⟨β, D, ⟨w, hw, hg⟩, fun i v hv => ?_⟩
  have hrat := (cost_iff d i v).mp ((he _ _ ((hw.mem_iff _).mpr i.ok)).mp hv)
  obtain ⟨b, hb, hp⟩ := recip_cut (mul_pos (mul_pos hd i.npos) i.next.npos)
  exact ⟨hrat, rational_unique h hb hrat ▸ hp⟩

theorem bound_iff (d i : Num h) (v : M) :
    bound d.val i.val v ↔
      ∀ a b : Num h, 0 < b → app v a.val b.val → a * (d * i.next) < i * b := by
  constructor
  · intro he a b hb ha
    obtain ⟨j, s, hj, hs, hlt⟩ := he _ _ (Num.frac a hb) ha
    rw [zf_succ_unique h hj i.is_next] at hs
    rw [zf_mul_unique h hs (Num.muls d i.next)] at hlt
    exact Num.ratio.mp hlt
  · intro he x y hf ha
    let a : Num h := ⟨x, hf.1⟩
    let b : Num h := ⟨y, hf.2.1⟩
    have hlt := he a b (Num.pos hf.2.2) ha
    exact ⟨_, _, i.is_next, Num.muls d i.next,
      (Num.ratio (a := a) (b := b) (c := i) (d := d * i.next)).mpr hlt⟩

theorem telescoping {d i a b e : Num h}
    (ha : a * (d * i.next) ≤ i * e)
    (hb : b * (d * i.next * i.next.next) ≤ e) :
    (a + b) * (d * i.next.next) ≤ i.next * e := by
  have hid : i * i.next.next + 1 = i.next * i.next := by
    rw [Num.next_mul, Num.mul_next, add_assoc, Num.succ_one]
  apply (mul_le_mul_iff_left₀ i.npos).mp
  calc
    (a + b) * (d * i.next.next) * i.next =
      a * (d * i.next) * i.next.next + b * (d * i.next * i.next.next) := by
        rw [add_mul, add_mul]
        ac_rfl
    _ ≤ i * e * i.next.next + e :=
      add_le_add (mul_le_mul_of_nonneg_right ha i.next.npos.le) hb
    _ = (i * i.next.next + 1) * e := by rw [add_mul, one_mul]; ac_rfl
    _ = i.next * e * i.next := by rw [hid]; ac_rfl



theorem bound_step {d i : Num h} {v y s b : M} (hd : 0 < d)
    (hv : bound d.val i.val v) (hs : sumCut v y s) (hy : sub y b)
    (hb : rationalValue b (1 : Num h).val (d * i.next * i.next.next).val) :
    bound d.val i.next.val s := by
  apply (bound_iff d i.next s).mpr
  intro x z hz hsx
  obtain ⟨A, B, E, K, hA, hB, hAv, hBy, hK, hlt⟩ := (hs _ _ (Num.frac x hz)).mp hsx
  let a : Num h := ⟨A, hA.1⟩
  let c : Num h := ⟨B, hB.1⟩
  let e : Num h := ⟨E, hA.2.1⟩
  have he : 0 < e := Num.pos hA.2.2
  have ha : a * (d * i.next) ≤ i * e := by
    rcases hAv with hz' | ha
    · have h0 : a = 0 := Num.ext (zf_zero_unique h hz' (Num.is_zero h))
      rw [h0, Num.z_mul]
      exact Num.nonneg _
    · exact ((bound_iff d i v).mp hv a e he ha).le
  have hc : c * (d * i.next * i.next.next) ≤ e := by
    rcases hBy with hz' | ⟨p, hp, hpy⟩
    · have h0 : c = 0 := Num.ext (zf_zero_unique h hz' (Num.is_zero h))
      rw [h0, Num.z_mul]
      exact he.le
    · have hc' := (hb.2.2 B E hB).mp ⟨p, hp, hy _ hpy⟩
      have hle : c * (d * i.next * i.next.next) < 1 * e := Num.ratio.mp hc'
      rw [one_mul] at hle
      exact hle.le
  rw [zf_add_unique h hK (Num.adds a c)] at hlt
  have hin : x * e < (a + c) * z := Num.ratio.mp hlt
  exact Num.transposed he hz (mul_pos hd i.next.npos) hin (telescoping ha hc)

/-- Monotonicity derived from two-term additivity on Borel differences. -/
theorem mono (h : M ⊨ zf) {μ X Y x y : M} (hm : borelProbability μ)
    (hx : app μ X x) (hy : app μ Y y) (hxy : sub X Y) : sub x y := by
  obtain ⟨Z, hz, hd⟩ := MeasureLimits.borel_diff h (borel_of_value hm hy) (borel_of_value hm hx)
  obtain ⟨z, hv, _⟩ := hm.value hz
  obtain ⟨U, u, _, hu, hU, hsum⟩ :=
    two_term h hm hx hv (fun r hX hZ => ((hd r).mp hZ).2 hX)
  have eqU : U = Y := by
    refine zf_extensionality h U Y (fun r => (hu r).trans ⟨?_, ?_⟩)
    · exact fun h' => h'.elim (hxy r) (fun hZ => ((hd r).mp hZ).1)
    · intro hY
      by_cases hX : mem r X
      · exact Or.inl hX
      · exact Or.inr ((hd r).mpr ⟨hY, hX⟩)
  subst U
  have equ := measure_unique hm hU hy
  subst u
  exact cut_sub h (cut_of_value hm hx) (sum_mono_left h (cut_of_value hm hx) hsum)

theorem bound_union {d i : Num h} {μ X Y Z x y z b : M} (hm : borelProbability μ)
    (hd : 0 < d) (hx : app μ X x) (hy : app μ Y y) (hz : app μ Z z)
    (hu : ∀ r, mem r Z ↔ mem r X ∨ mem r Y) (hcost : sub y b)
    (hb : rationalValue b (1 : Num h).val (d * i.next * i.next.next).val)
    (hbound : bound d.val i.val x) : bound d.val i.next.val z := by
  obtain ⟨W, hw, hw'⟩ := MeasureLimits.borel_diff h (borel_of_value hm hy) (borel_of_value hm hx)
  obtain ⟨w, hv, _⟩ := hm.value hw
  obtain ⟨U, u, _, he, hU, hsum⟩ :=
    two_term h hm hx hv (fun r hX hW => ((hw' r).mp hW).2 hX)
  have eqU : U = Z := by
    refine zf_extensionality h U Z (fun r => (he r).trans (Iff.trans ?_ (hu r).symm))
    constructor
    · exact fun h' => h'.elim Or.inl (fun hW => Or.inr ((hw' r).mp hW).1)
    · rintro (hX | hY)
      · exact Or.inl hX
      by_cases hX : mem r X
      · exact Or.inl hX
      · exact Or.inr ((hw' r).mpr ⟨hY, hX⟩)
  subst U
  have equ := measure_unique hm hU hz
  subst u
  have hwle := mono h hm hv hy (fun r hr => ((hw' r).mp hr).1)
  exact bound_step hd hbound hsum (fun p hp => hcost p (hwle p hp)) hb



/-- Union over the strict initial segment i. -/
def portion (F i X : M) : Prop :=
  ∀ r, mem r X ↔ ∃ j B, mem j i ∧ app F j B ∧ mem r B

def portionGraph (F i p : M) : Prop := ∃ X, orderedPair p i X ∧ portion F i X

def paid (μ F d i : M) : Prop :=
  ∃ X x, portion F i X ∧ app μ X x ∧ bound d i x

private theorem dportion {α : Type} (F i X : α) :
    Expressible (M := M) (fun valuation => portion (valuation F) (valuation i) (valuation X)) :=
  (dall (Code.diff (dmem (.inr ()) (.inl X)) (dex (dex (dand (dmem (.inl (.inr ())) (.inl (.inl (.inl i)))) (dand (dapp (.inl (.inl (.inl F))) (.inl (.inr ())) (.inr ())) (dmem (.inl (.inl (.inr ()))) (.inr ()))))))))


private theorem dportionGraph {α : Type} (F i p : α) :
    Expressible (M := M) (fun valuation => portionGraph (valuation F) (valuation i) (valuation p)) :=
  (dex (dand (dorderedPair (.inl p) (.inl i) (.inr ())) (dportion (.inl F) (.inl i) (.inr ()))))


private theorem dpaid {α : Type} (μ F d i : α) :
    Expressible (M := M) (fun valuation => paid (valuation μ) (valuation F) (valuation d) (valuation i)) :=
  (dex (dex (dand (dportion (.inl (.inl F)) (.inl (.inl i)) (.inl (.inr ()))) (dand (dapp (.inl (.inl μ)) (.inl (.inr ())) (.inr ())) (dbound (.inl (.inl d)) (.inl (.inl i)) (.inr ()))))))



theorem portion.unique (h : M ⊨ zf) {F i X Y : M} (hx : portion F i X) (hy : portion F i Y) :
    X = Y :=
  zf_extensionality h X Y (fun r => (hx r).trans (hy r).symm)

theorem portion.step {F D i j X Y Z : M} (hf : sequenceIn F D)
    (hj : succ i j) (hx : portion F i X) (hy : app F i Y)
    (hu : ∀ r, mem r Z ↔ mem r X ∨ mem r Y) : portion F j Z := by
  obtain ⟨_, _, hg⟩ := hf
  intro r
  refine (hu r).trans ⟨?_, ?_⟩
  · rintro (hr | hr)
    · obtain ⟨k, B, hk, hb, hm⟩ := (hx r).mp hr
      exact ⟨k, B, (hj _).mpr (Or.inl hk), hb, hm⟩
    · exact ⟨i, Y, hj.self, hy, hr⟩
  · rintro ⟨k, B, hk, hb, hm⟩
    rcases (hj k).mp hk with he | rfl
    · exact Or.inl ((hx r).mpr ⟨k, B, he, hb, hm⟩)
    · exact Or.inr (app_unique hg hb hy ▸ hm)

theorem finite_paid {μ β Y F D : M} {d : Num h} (hm : borelProbability μ)
    (hd : 0 < d) (hβ : sequenceIn β Y)
    (hr : ∀ i : Num h, ∀ v, app β i.val v →
      rationalValue v (1 : Num h).val (d * i.next * i.next.next).val ∧ ¬zero v)
    (hf : sequenceIn F D)
    (hcost : ∀ k B a, nat k → app F k B → app β k a → ∃ v, app μ B v ∧ sub v a) :
    ∀ i, nat i → paid μ F d.val i := by
  have hdef : (Set.univ : Set M).Definable₁ L {i | paid μ F d.val i} :=
    parameters (M := M) (n := 3) (k := 1)
      (dpaid (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![μ, F, d.val]
  refine zf_induction h hdef ?_ ?_
  · intro i hi
    obtain ⟨_, _, _, _, _, ⟨_, _, z, _, _, _, hz, _, _, hzero⟩, _⟩ := hm
    have hzi := zf_zero_unique h hz hi
    subst z
    refine ⟨i, i, ?_, hzero, ?_⟩
    · intro r
      constructor
      · exact fun hm => (hi r hm).elim
      · rintro ⟨k, _, hk, _⟩
        exact (hi k hk).elim
    · rintro _ _ _ ⟨p, _, hp⟩
      exact (hi p hp).elim
  · intro i j hi ih hij
    let n : Num h := ⟨i, hi⟩
    obtain ⟨X, x, hx, hv, hbound⟩ := ih
    obtain ⟨B, hb⟩ := MeasureLimits.read hf hi
    obtain ⟨a, ha⟩ := MeasureLimits.read hβ hi
    obtain ⟨b, hb', hsub⟩ := hcost _ _ _ hi hb ha
    obtain ⟨e, he⟩ := zf_empty h
    obtain ⟨o, ho⟩ := zf_succ h e
    obtain ⟨G, C, hg, hbg, hp⟩ := pad_sequence h he ho (borel_of_value hm hv) (borel_of_value hm hb')
    obtain ⟨U, hU, hgu⟩ := zf_borel_union h hg hbg
    have hu := pad_union h he ho hp hgu
    obtain ⟨u, hu', _⟩ := hm.value hU
    have hcostU := bound_union (i := n) hm hd hv hb' hu' hu hsub (hr n a ha).1 hbound
    exact ⟨U, u, hx.step hf hij hb hu, hu', zf_succ_unique h n.is_next hij ▸ hcostU⟩

theorem finite_sequence (h : M ⊨ zf) {μ F d : M} (hm : borelProbability μ)
    (hpaid : ∀ i, nat i → paid μ F d i) :
    ∃ G C, sequenceIn G C ∧
      (∀ i X, nat i → app G i X → portion F i X) ∧
      (∀ i X, nat i → app G i X → borel X) ∧
      (∀ i j X Y, nat i → succ i j → app G i X → app G j Y → sub X Y) := by
  obtain ⟨W, hw⟩ := zf_omega h
  obtain ⟨C, hc, _⟩ := zf_borelFamily h
  have hd : (Set.univ : Set M).Definable₂ L {q | portionGraph F q.1 q.2} :=
    parameters (M := M) (n := 1) (k := 2)
      (dportionGraph (α := Fin 1 ⊕ Fin 2) (.inl 0) (.inr 0) (.inr 1)) ![F]
  have ht : ∀ i, mem i W → ∃! X, portion F i X := by
    intro i hi
    obtain ⟨X, _, hx, _⟩ := hpaid i ((hw.mem_iff _).mp hi)
    exact ⟨X, hx, fun Y hy => hy.unique h hx⟩
  have hb : ∀ i X, mem i W → portion F i X → mem X C := by
    intro i X hi hx
    obtain ⟨Z, z, hz, hv, _⟩ := hpaid i ((hw.mem_iff _).mp hi)
    exact (hc.2 _).mpr (hz.unique h hx ▸ borel_of_value hm hv)
  obtain ⟨G, hg, he⟩ := CodeChoice.replaceGraph h W C (portion F) hd ht hb
  have he' : ∀ i X, nat i → app G i X → portion F i X :=
    fun i X hi => (he i X ((hw.mem_iff _).mpr hi)).mp
  refine ⟨G, C, ⟨W, hw, hg⟩, he', fun _ _ _ ha => (hc.2 _).mp (app_typed hg ha).2, ?_⟩
  intro i j X Y hi hij hx hy r hr
  obtain ⟨k, B, hk, hb', hm'⟩ := (he' i X hi hx r).mp hr
  exact (he' j Y (nat.succ h hi hij) hy r).mpr ⟨k, B, (hij _).mpr (Or.inl hk), hb', hm'⟩




/-- Every rational in the union cut is strictly below 1/d. Passing
from finite unions to the full union uses continuity from below. -/
theorem union_bound {μ β Y F D : M} {d : Num h} (hm : borelProbability μ)
    (hd : 0 < d) (hβ : sequenceIn β Y)
    (hr : ∀ i : Num h, ∀ a, app β i.val a →
      rationalValue a (1 : Num h).val (d * i.next * i.next.next).val ∧ ¬zero a)
    (hf : sequenceIn F D)
    (hcost : ∀ k B a, nat k → app F k B → app β k a → ∃ x, app μ B x ∧ sub x a) :
    ∃ U u, borel U ∧ unionOf F U ∧ app μ U u ∧
      ∀ x y, app u x y → ratioLT x y (1 : Num h).val d.val := by
  have hpaid := finite_paid hm hd hβ hr hf hcost
  obtain ⟨G, C, hg, he, hb, hinc⟩ := finite_sequence h hm hpaid
  obtain ⟨U, hU, hu⟩ := zf_borel_union h hg hb
  obtain ⟨u, hμ, hc, _⟩ := hm.value hU
  refine ⟨U, u, hU, ?_, hμ, ?_⟩
  · intro r
    refine (hu r).trans ⟨?_, ?_⟩
    · rintro ⟨j, Z, hj, hz, hr⟩
      obtain ⟨i, X, hi, hx, hX⟩ := (he j Z hj hz r).mp hr
      exact ⟨i, X, nat.mem_nat h hj i hi, hx, hX⟩
    · rintro ⟨i, X, hi, hx, hX⟩
      obtain ⟨j, hij⟩ := zf_succ h i
      have hj := nat.succ h hi hij
      obtain ⟨Z, hz⟩ := MeasureLimits.read hg hj
      exact ⟨j, Z, hj, hz, (he j Z hj hz r).mpr ⟨i, X, hij.self, hx, hX⟩⟩
  intro a b hab
  have hfrac := (app_fraction hc hab).1
  let A : Num h := ⟨a, hfrac.1⟩
  let B : Num h := ⟨b, hfrac.2.1⟩
  have hB : 0 < B := Num.pos hfrac.2.2
  obtain ⟨p, hp, hpu⟩ := hab
  obtain ⟨i, X, x, hi, hx, hvx, hpx⟩ := hm.continuous_below h hg hb hinc hu hμ hpu
  obtain ⟨Z, z, hz, hvz, hz'⟩ := hpaid i hi
  have eZ := hz.unique h (he i X hi hx)
  subst Z
  have ez := measure_unique hm hvz hvx
  subst z
  let n : Num h := ⟨i, hi⟩
  have hlt := (bound_iff d n x).mp hz' A B hB ⟨p, hp, hpx⟩
  have hn : n * d ≤ 1 * (d * n.next) := by
    rw [one_mul, Num.mul_next, mul_comm d n]
    exact (Num.inc (n * d) hd).le
  exact (Num.ratio (a := A) (b := B) (c := 1) (d := d)).mpr
    (Num.transposed (mul_pos hd n.npos) hB hd hlt hn)


end Budget

/-- An internal positive rational budget for the direct measure game.
Any sequence charged within this budget misses a point of the given set. -/
theorem zf_budget (h : M ⊨ zf) {μ P v : M} (hm : borelProbability μ)
    (hv : app μ P v) (hp : ¬zero v) :
    ∃ β Y, sequenceIn β Y ∧
      (∀ k a, nat k → app β k a → unitCut a ∧ ¬zero a ∧ ∃ x y, rationalValue a x y) ∧
      ∀ F D, sequenceIn F D →
        (∀ k B a, nat k → app F k B → app β k a → ∃ w, app μ B w ∧ sub w a) →
        ∃ r, mem r P ∧ ¬ inUnion F r := by
  obtain ⟨b, hf, hcut⟩ := positive_scale h (cut_of_value hm hv) hp (1 : Budget.Num h).ok
  let d : Budget.Num h := ⟨b, hf.2.1⟩
  have hd : 0 < d := Budget.Num.pos hf.2.2
  obtain ⟨β, Y, hβ, hr⟩ := Budget.costs hd
  refine ⟨β, Y, hβ, ?_, ?_⟩
  · intro k a hk ha
    obtain ⟨hval, hn⟩ := hr ⟨k, hk⟩ a ha
    exact ⟨hval.1, hn, _, _, hval⟩
  intro F D he hcost
  obtain ⟨U, u, _, hu, hvu, hlt⟩ := Budget.union_bound hm hd hβ hr he hcost
  by_contra hn
  have hPU : sub P U := fun r hP => (hu r).mpr
    (Classical.byContradiction (fun hne => hn ⟨r, hP, hne⟩))
  obtain ⟨p, hpair, hpv⟩ := hcut
  have hratio := hlt _ _ ⟨p, hpair, Budget.mono h hm hv hvu hPU p hpv⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := hratio
  exact zf_no_mem_self h y (zf_mul_unique h hx hy ▸ hxy)

/-- The same construction works at any positive internal cut, with no
assumption that the cut occurs as the measure of a Borel set. -/
theorem zf_budget_cut (h : M ⊨ zf) {μ b : M} (hm : borelProbability μ)
    (hb : unitCut b) (hp : ¬zero b) :
    ∃ β Y, sequenceIn β Y ∧
      (∀ k x, nat k → app β k x → unitCut x ∧ ¬zero x) ∧
      ∀ F D, sequenceIn F D →
        (∀ k B a, nat k → app F k B → app β k a → ∃ v, app μ B v ∧ sub v a) →
        ∃ U v, borel U ∧ unionOf F U ∧ app μ U v ∧ sub v b := by
  obtain ⟨e, hf, hcut⟩ := positive_scale h hb hp (1 : Budget.Num h).ok
  let d : Budget.Num h := ⟨e, hf.2.1⟩
  have hd : 0 < d := Budget.Num.pos hf.2.2
  obtain ⟨β, Y, hβ, hr⟩ := Budget.costs hd
  refine ⟨β, Y, hβ, ?_, ?_⟩
  · intro k x hk hx
    obtain ⟨hval, hn⟩ := hr ⟨k, hk⟩ x hx
    exact ⟨hval.1, hn⟩
  intro F D he hcost
  obtain ⟨U, v, hU, hu, hv, hlt⟩ := Budget.union_bound hm hd hβ hr he hcost
  have hc := cut_of_value hm hv
  refine ⟨U, v, hU, hu, hv, cut_sub h hc ?_⟩
  intro x y hxy
  exact (hb.2 x y (app_fraction hc hxy).1).mpr ⟨_, _, hf, hcut, hlt x y hxy⟩

/-- A Borel set with measure above the budget remains positive after
removing any Borel union whose measure is bounded by the budget. -/
theorem zf_budget_remainder (h : M ⊨ zf) {μ P U p u b : M} (hm : borelProbability μ)
    (hp : app μ P p) (hu : app μ U u) (hbig : ¬sub p b) (hsmall : sub u b) :
    ∃ X x, borel X ∧ (∀ r, mem r X ↔ mem r P ∧ ¬mem r U) ∧ app μ X x ∧ ¬zero x := by
  obtain ⟨X, hX, hd⟩ := MeasureLimits.borel_diff h (borel_of_value hm hp) (borel_of_value hm hu)
  obtain ⟨x, hx, _⟩ := hm.value hX
  refine ⟨X, x, hX, hd, hx, ?_⟩
  intro hz
  obtain ⟨W, w, _, hw, hv, hs⟩ := two_term h hm hu hx
    (fun r hr hX' => ((hd r).mp hX').2 hr)
  have he := sum_zero h (cut_of_value hm hu) hz (cut_of_value hm hv) (Or.inl hs)
  subst w
  have hPW : sub P W := by
    intro r hr
    apply (hw r).mpr
    by_cases hm' : mem r U
    · exact Or.inl hm'
    exact Or.inr ((hd r).mpr ⟨hr, hm'⟩)
  exact hbig (fun t ht => hsmall t (Budget.mono h hm hp hv hPW t ht))

end IU822Internal
