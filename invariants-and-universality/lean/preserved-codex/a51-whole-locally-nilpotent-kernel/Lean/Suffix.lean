module

public import Rows

/-!
Segmented suffixes can be grouped by three pieces of data. These are
the depth, the spare length allowed at that depth, and the product of
the letters already read. Keeping the spare length accounts for long
individual segments in a first-visit path.
-/
@[expose] public section
noncomputable section
namespace Weiss.Ordered

open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
    {D : Alphabet G} {V A : Set X} {x y : X} {k n j l q a : ℕ} {e : ℤ}

def decay (D : Alphabet G) := 8 * (D.ncard+1)^2
def scale (D : Alphabet G) := 2 * (D.ncard+1)
def alphabetSize (D : Alphabet G) := 4 * scale D ^ 2 * decay D

omit [Group G] in
theorem decay_pos (D : Alphabet G) : 0 < decay D := by unfold decay; positivity
omit [Group G] in
theorem scale_pos (D : Alphabet G) : 0 < scale D := by unfold scale; positivity
omit [Group G] in
theorem symbols_pos (D : Alphabet G) : 0 < alphabetSize D := by
  unfold alphabetSize
  have := scale_pos D
  have := decay_pos D
  positivity

omit [Group G] in
theorem planLength (D : Alphabet G) (H K : ℕ) :
    ∃ q : ℕ, 0 < q ∧ K ≤ 2^q ∧
      4*(q*(H*(D.ncard+1)^(3*q)))*alphabetSize D ≤ (alphabetSize D)^q := by
  let s := alphabetSize D
  let q := 4*H*s + K + 1
  have b := power_two_bound q
  have a : 4*H*s ≤ 2^q := by omega
  have d : 2*2*(D.ncard+1)^3 ≤ s := by
    unfold s alphabetSize decay scale
    have : (D.ncard+1)^3 ≤ (D.ncard+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  refine ⟨q,by omega,by omega,?_⟩
  calc
    _ = (4*H*s) * q * (D.ncard+1)^(3*q) := by unfold s; ring
    _ ≤ 2^q * 2^q * (D.ncard+1)^(3*q) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul a (by omega))
    _ = (2*2*(D.ncard+1)^3)^q := by rw [pow_mul, mul_pow, mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left d _

theorem countPow {B : Type*} [Group B] {S : Set B} (t : Test S) (n : ℕ) :
    (S^n).ncard ≤ S.ncard^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,← singleton_one,ncard_singleton]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (ncard_mul_le (t.pow _).fin t.fin).trans (Nat.mul_le_mul_right _ ih)

theorem halfSum (n : ℕ) : ∑ i : Fin n, ((2:ℚ)^i.val)⁻¹ ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, inv_one, Fin.val_succ,pow_succ,mul_inv_rev,← Finset.mul_sum]
    linarith

abbrev Suffix (D : Alphabet G) (q : ℕ) :=
  Σ j : Fin q, Fin (2*j.val+1) × ↥(D^(2*j.val))

def weight (s : Suffix D q) := ((decay D : ℚ)^s.1.val)⁻¹

theorem weight_pos (s : Suffix D q) : 0 < weight s := by
  unfold weight
  have := decay_pos D
  positivity

theorem slotCount (n : ℕ) : 2*n+1 ≤ 4^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

@[instance_reducible] def suffixType (t : Test D) (q : ℕ) : Fintype (Suffix D q) :=
  let _ : ∀ j : ℕ, Fintype ↥(D^(2*j)) := fun _ => (t.pow _).fin.fintype
  inferInstanceAs (Fintype (Σ j : Fin q, Fin (2*j.val+1) × ↥(D^(2*j.val))))

theorem weight_budget (t : Test D) (q : ℕ) :
    let _ := suffixType t q
    ∑ s : Suffix D q, weight s ≤ 2 := by
  let _ : ∀ j : ℕ, Fintype ↥(D^(2*j)) := fun _ => (t.pow _).fin.fintype
  dsimp only [suffixType]
  rw [Fintype.sum_sigma]
  apply le_trans _ (halfSum q)
  apply Finset.sum_le_sum
  intro i _
  have h : (2*i.val+1) * (D^(2*i.val)).ncard * 2^i.val ≤ (decay D)^i.val := by
    calc
      _ ≤ 4^i.val * (D.ncard+1)^(2*i.val) * 2^i.val :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (slotCount _)
          ((countPow t _).trans (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by
        unfold decay
        rw [pow_mul,mul_pow,show 8 = 4*2 by decide, mul_pow]
        ring
  simp only [weight,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_prod,Fintype.card_fin,fintypeCard_eq_ncard]
  rw [← div_eq_mul_inv,← one_div]
  have pos := decay_pos D
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h

def hit [MeasurableSpace X] (Q : Tile G X) (s : Suffix D q) (x : X) :=
  Q.cut (s.2.2.val.1 • x)

def marked (e : ℤ) (V : Set X) (f : X → Fin a) (s : Suffix D q) (c : Fin a) (x : X) :=
  ∃ k ≤ s.2.1.val+2, ∃ g, Word D k (-e) g ∧
    Fast D (-e) (V ∩ {y | f y = c}) (q-s.1.val-1) (s.2.1.val+2-k) (g • x)

variable [MeasurableSpace X] {P Q : Tile G X}

theorem markedBorel [Countable G] (ha : BorelAction G X)
    (mv : MeasurableSet V) {f : X → Fin a} (mf : Fibers f)
    (s : Suffix D q) (c : Fin a) : Borel (marked e V f s c) :=
  borel_ex fun _ => (borel_const _).and (borel_ex fun g =>
    (borel_const _).and ((fast_borel ha (mv.inter (mf c)) D (-e) _ _).comp (ha g)))

structure Ranked (b : Board D A q P Q) (V : Set X) (e : ℤ) where
  sub : V ⊆ A
  meas : MeasurableSet V
  rank : X → ℕ
  borel : Fibers rank
  bound : ℕ
  bounded : ∀ x, rank x < bound
  same : ∀ x ∈ V, ∀ y ∈ V, b.SameList x y → rank x = rank y
  lower : ∀ x ∈ V, ∀ g, Word D (2*q) (-e) g → g • x ∈ V → rank (g • x) < rank x

namespace Ranked

variable {b : Board D A q P Q} (r : Ranked b V e)

include r in
theorem row (t : Test D) {s : Suffix D q} (hx : x ∈ V) (hy : y ∈ V) (h : hit Q s x = hit Q s y) :
    b.SameList x y :=
  b.row _ (r.sub hx) _ (r.sub hy) _ s.2.2.val.2.toAdd
    ((show Word D (2*s.1.val) _ s.2.2.val.1 from s.2.2.property).longer
      t (by omega)) h

theorem fastSame (t : Test D) {f g : X → Fin a} {c : Fin a}
    (same : ∀ y ∈ V, r.rank y < l → f y = g y)
    (h : Fast D (-e) (V ∩ {y | f y = c}) n k x) (le : k + 2*n ≤ 2*q)
    (lt : r.rank x < l) : Fast D (-e) (V ∩ {y | g y = c}) n k x := by
  induction n generalizing k x with
  | zero => exact ⟨h.start.1,(same x h.start.1 lt).symm.trans h.start.2⟩
  | succ n ih =>
    obtain ⟨⟨hx,cx⟩,i,b,w,u,v⟩ := h
    have rlt := r.lower x hx w (u.longer t (by omega)) v.start.1
    exact ⟨⟨hx,(same x hx lt).symm.trans cx⟩,i,b,w,u,ih v (by omega) (rlt.trans lt)⟩

theorem markSame (t : Test D) {f g : X → Fin a} {c : Fin a} {s : Suffix D q}
    (same : ∀ y ∈ V, r.rank y < l → f y = g y)
    (hx : x ∈ V) (le : r.rank x ≤ l) (h : marked e V f s c x) : marked e V g s c x := by
  obtain ⟨i,u,w,d,a⟩ := h
  have h₁ := s.2.1.isLt
  have h₂ := s.1.isLt
  have lt := r.lower x hx w (d.longer t (by omega)) a.start.1
  exact ⟨i,u,w,d,r.fastSame t same a (by omega) (lt.trans_le le)⟩

def Balanced (V : Set X) (P Q : Tile G X) (D : Alphabet G) (e : ℤ)
    (q : ℕ) (f : X → Fin a) (s : Suffix D q) (c : Fin a) (y : X) :=
  RowBound V (hit Q) (marked e V f) weight P.size f s c y

theorem update (t : Test D) {f g : X → Fin a} {s : Suffix D q} {c : Fin a}
    (same : ∀ y ∈ V, r.rank y < l → f y = g y)
    (hx : x ∈ V) (le : r.rank x ≤ l)
    (good : RowBound V (hit Q) (marked e V f) weight P.size g s c (hit Q s x)) :
    Balanced V P Q D e q g s c (hit Q s x) := by
  have eq (z) (hz : z ∈ V) (h : hit Q s z = hit Q s x) :
      marked e V f s c z ↔ marked e V g s c z := by
    have lz := (r.same _ hz _ hx (r.row t hz hx h)).le.trans le
    exact ⟨r.markSame t same hz lz,r.markSame t (fun y hy u => (same y hy u).symm) hz lz⟩
  have a : {z | z ∈ V ∧ g z = c ∧ hit Q s z = hit Q s x ∧ marked e V f s c z} =
      {z | z ∈ V ∧ g z = c ∧ hit Q s z = hit Q s x ∧ marked e V g s c z} := by
    ext z
    exact and_congr_right fun h => and_congr_right fun _ => and_congr_right (eq z h)
  have d : {z | z ∈ V ∧ hit Q s z = hit Q s x ∧ marked e V f s c z} =
      {z | z ∈ V ∧ hit Q s z = hit Q s x ∧ marked e V g s c z} := by
    ext z
    exact and_congr_right fun h => and_congr_right (eq z h)
  unfold RowBound at good
  rw [a,d] at good
  exact good

variable [Countable G] [StandardBorelSpace X]

theorem stages (ha : BorelAction G X) (t : Test D) (pos : 0 < a) (n : ℕ) :
    ∃ f : X → Fin a, Fibers f ∧
      (∀ x ∈ V, ∀ y ∈ V, P.cut x = P.cut y → f x = f y) ∧
      ∀ s c, ∀ x ∈ V, r.rank x < n → Balanced V P Q D e q f s c (hit Q s x) := by
  let _ : Nonempty (Fin a) := ⟨⟨0,pos⟩⟩
  let _ := suffixType t q
  induction n with
  | zero =>
    exact ⟨fun _ => ⟨0,pos⟩,fun _ => borel_const _,fun _ _ _ _ _ => rfl,
      fun _ _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨f,mf,cell,ok⟩ := ih
    let U := {x | x ∈ V ∧ r.rank x = n}
    have mu : MeasurableSet U := r.meas.inter (r.borel n)
    have h (s : Suffix D q) : Measurable (hit Q s) := Q.measurable.comp (ha _)
    have ob (s : Suffix D q) (x : X) : Orbit G x (hit Q s x) :=
      (orbit_equiv G X).trans ⟨s.2.2.val.1,rfl⟩ (Q.near _).orbit
    have same : ∀ x ∈ U, ∀ y ∈ U, ∀ s : Suffix D q, hit Q s x = hit Q s y →
        b.chart 0 x = b.chart 0 y :=
      fun _ hx _ hy _ e => Board.center (r.row t hx.1 hy.1 e)
    obtain ⟨v,mv,part,bal⟩ := b.roundHere ha mu
      (fun _ hx => r.sub hx.1) h ob same (markedBorel (e := e) ha r.meas mf)
        weight_pos (weight_budget t q)
    let g (x : X) := if x ∈ U then v x else f x
    have stay : ∀ x ∈ V, r.rank x < n → f x = g x := fun x _ hn =>
      (ite_eq_right_iff.mpr fun h => False.elim (hn.ne h.2)).symm
    have mg : Fibers g := by
      have eg : g = fun x => @ite (Fin a) (x ∈ U) (propDecidable _) (v x) (f x) := by
        funext x
        by_cases hy : x ∈ U <;> simp [g,hy]
      rw [eg]
      exact switch mu mv mf
    refine ⟨g,mg,?_,?_⟩
    · intro x hx y hy eq
      have sameRank := r.same x hx y hy (b.part x (r.sub hx) y (r.sub hy) eq)
      have u : x ∈ U ↔ y ∈ U := by simp [U,sameRank,hx,hy]
      by_cases a : x ∈ U
      · simp only [g,ite_eq_left a,ite_eq_left (u.mp a)]
        exact part _ a _ (u.mp a) eq
      simp only [g,ite_eq_right a,ite_eq_right (mt u.mpr a)]
      exact cell x hx y hy eq
    intro s c x hx lt
    apply r.update t stay hx (by omega)
    have align (y) (hy : y ∈ V) (a : hit Q s y = hit Q s x) :
        r.rank y = r.rank x := r.same _ hy _ hx (r.row t hy hx a)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|l
    · exact row_subset (ok s c x hx l) Subset.rfl (fun _ hy _ => hy)
        (fun y hy eq => by rw [stay y hy ((align y hy eq).trans_lt l)])
    exact row_subset (bal s c _) (fun _ hu => hu.1)
      (fun y hy eq => ⟨hy,(align y hy eq).trans l⟩)
      (fun _ h _ => by simp only [g,ite_eq_left h])

include r in
theorem assign (ha : BorelAction G X) (t : Test D) (pos : 0 < a) :
    ∃ f : X → Fin a, Fibers f ∧
      (∀ x ∈ V, ∀ y ∈ V, P.cut x = P.cut y → f x = f y) ∧
      ∀ s c y, Balanced V P Q D e q f s c y := by
  obtain ⟨f,m,cell,ok⟩ := r.stages ha t pos r.bound
  refine ⟨f,m,cell,fun s c y => ?_⟩
  by_cases h : ∃ x ∈ V, hit Q s x = y
  · obtain ⟨x,hx,rfl⟩ := h
    exact ok s c x hx (r.bounded x)
  exact row_empty h

end Ranked
end Weiss.Ordered
end
end
