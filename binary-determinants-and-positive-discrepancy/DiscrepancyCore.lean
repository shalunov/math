module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Primitive nonnegative integer rays and the packing direction.
    Incidence columns may repeat. A vector records their multiplicities. -/
namespace BinaryDiscrepancy

variable {I J : Type} [Fintype J] {B : I → J → ℕ}
variable {w x y : J → ℕ} {e d n : ℕ}

/-- Total in a row, counting column multiplicities. -/
def row (B : I → J → ℕ) (w : J → ℕ) (i : I) : ℕ := ∑ j, B i j * w j

def Uniform (B : I → J → ℕ) (w : J → ℕ) (d : ℕ) : Prop := ∀ i, row B w i = d

def used (w : J → ℕ) : Set J := {j | 0 < w j}

def Split (B : I → J → ℕ) (w : J → ℕ) (n : ℕ) : Prop :=
  ∃ y ≤ w, Uniform B y n

def scaled (k : ℕ) (x : J → ℕ) (j : J) := k * x j

/-- On its support, every nonnegative integral solution to a constant
right-hand side is a whole multiple of this one. -/
def Ray (B : I → J → ℕ) (w : J → ℕ) (d : ℕ) : Prop :=
  0 < d ∧ Uniform B w d ∧
    ∀ (x : J → ℕ) (e : ℕ), used x ⊆ used w → Uniform B x e →
      ∃ k : ℕ, e = k * d ∧ x = scaled k w

@[simp] lemma row_zero (B : I → J → ℕ) (i : I) : row B 0 i = 0 := by
  simp [row]

lemma row_add (B : I → J → ℕ) (x y : J → ℕ) (i : I) :
    row B (x+y) i = row B x i + row B y i := by
  simp [row, Nat.mul_add, Finset.sum_add_distrib]

lemma Uniform.add (h : Uniform B x d) (g : Uniform B y e) :
    Uniform B (x+y) (d+e) := fun i => by rw [row_add, h i, g i]

lemma Uniform.scale (h : Uniform B x d) (k : ℕ) :
    Uniform B (scaled k x) (k*d) := by
  intro i
  rw [← h i]
  unfold row scaled
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => Nat.mul_left_comm _ _ _)

lemma Uniform.sub (h : Uniform B x d) (g : Uniform B y e) (hle : y ≤ x) :
    Uniform B (x-y) (d-e) := by
  intro i
  have he : x - y + y = x := funext fun j => Nat.sub_add_cancel (hle j)
  have t := row_add B (x-y) y i
  rw [he, h i, g i] at t
  omega

lemma Uniform.le [Nonempty I] (h : Uniform B x d) (g : Uniform B y e) (hle : x ≤ y) :
    d ≤ e := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [← h i, ← g i]
  exact Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (hle j))

lemma Uniform.nonempty [Nonempty I] (h : Uniform B x d) (hp : 0<d) :
    (used x).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty I›
  by_contra hc
  have ez : x = 0 := by
    funext j
    exact Nat.eq_zero_of_not_pos (fun h => hc ⟨j,h⟩)
  have t := h i
  rw [ez, row_zero] at t
  omega

omit [Fintype J] in
lemma used_le {x y : J → ℕ} (h : x ≤ y) : used x ⊆ used y :=
  fun j hj => Nat.lt_of_lt_of_le hj (h j)

omit [Fintype J] in
lemma scale_used (k : ℕ) (w : J → ℕ) : used (scaled k w) ⊆ used w := by
  intro j h
  exact Nat.pos_of_mul_pos_left h

omit [Fintype J] in
lemma pointwise_mul {a b : ℕ} (hab : a ≤ b) (w : J → ℕ) :
    scaled a w ≤ scaled b w := fun j => Nat.mul_le_mul_right (w j) hab

omit [Fintype J] in
lemma used_sub (x y : J → ℕ) : used (x-y) ⊆ used x :=
  used_le (fun j => Nat.sub_le (x j) (y j))

lemma side_bound (h : (used x).Nonempty) (hs : used x ⊆ used w) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ scaled b x ≤ scaled a w ∧
      ∃ j ∈ used w, scaled b x j = scaled a w j := by
  classical
  let S := (used x).toFinset
  have hS : ∀ j, j ∈ S ↔ 0 < x j := fun _ => Set.mem_toFinset
  obtain ⟨j, hj⟩ := h
  have hne : S.Nonempty := ⟨j, (hS j).mpr hj⟩
  let a := ∏ j ∈ S, x j
  have ha : 0 < a := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
    (fun j hj => ((hS j).mp hj).ne'))
  have hd : ∀ j ∈ S, x j ∣ a := fun j hj => Finset.dvd_prod_of_mem x hj
  let p := fun j => a / x j * w j
  have hmul : ∀ j ∈ S, p j * x j = a * w j := by
    intro j hmem
    unfold p
    rw [Nat.mul_comm, ← Nat.mul_assoc, Nat.mul_div_cancel' (hd j hmem)]
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S p hne
  have hw : 0 < w i := hs ((hS i).mp hi)
  have hb : 0 < p i := Nat.pos_of_mul_pos_right ((hmul i hi).symm ▸ Nat.mul_pos ha hw)
  refine ⟨a, p i, ha, hb, ?_, i, hw, hmul i hi⟩
  intro k
  change p i * x k ≤ a * w k
  by_cases hk : k ∈ S
  · rw [← hmul k hk]
    exact Nat.mul_le_mul_right _ (hmin k hk)
  · have hz := Nat.eq_zero_of_not_pos (mt (hS k).mpr hk)
    simp [hz]

/-- No regular positive piece fits on a proper subsupport. -/
def Thin (B : I → J → ℕ) (w : J → ℕ) : Prop :=
  ∀ {x : J → ℕ} {e : ℕ}, 0 < e → Uniform B x e → used x ⊆ used w → used w ⊆ used x

lemma Thin.matching [Nonempty I] (hw : Uniform B w d) (ht : Thin B w)
    (hx : Uniform B x e) (hs : used x ⊆ used w) (hn : (used x).Nonempty) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ scaled b x ≤ scaled a w ∧ a*d = b*e := by
  obtain ⟨a,b,ha,hb,hle,j,hj,hj'⟩ := side_bound hn hs
  have hdeg := (hx.scale b).le (hw.scale a) hle
  refine ⟨a,b,ha,hb,hle,?_⟩
  by_contra hne
  have hpos : 0 < a*d-b*e := by omega
  have hr := (hw.scale a).sub (hx.scale b) hle
  have hs' := (used_sub (scaled a w) (scaled b x)).trans (scale_used _ w)
  have hmem := ht hpos hr hs' hj
  change 0 < scaled a w j - scaled b x j at hmem
  omega

lemma Thin.eq_zero [Nonempty I] (hw : Uniform B w d) (hp : 0<d) (ht : Thin B w)
    (hx : Uniform B x 0) (hs : used x ⊆ used w) : x = 0 := by
  funext j
  apply Nat.eq_zero_of_not_pos
  intro hj
  obtain ⟨a,b,ha,_,_,h⟩ := ht.matching hw hx hs ⟨j,hj⟩
  have h' := Nat.mul_pos ha hp
  rw [Nat.mul_zero] at h
  omega

lemma Thin.cmp [Nonempty I] (hw : Uniform B w d) (hp : 0<d) (ht : Thin B w)
    (hx : Uniform B x e) (hs : used x ⊆ used w) (hle : d≤e) : w≤x := by
  obtain ⟨a,b,ha,hb,hbxa,he⟩ := ht.matching hw hx hs (hx.nonempty (hp.trans_le hle))
  have hba := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left b hle).trans he.ge) hp
  have hr := (hw.scale a).sub (hx.scale b) hbxa
  rw [he, Nat.sub_self] at hr
  have hsub := (used_sub (scaled a w) (scaled b x)).trans (scale_used _ w)
  have hz := ht.eq_zero hw hp hr hsub
  intro j
  have hv := congrFun hz j
  change a*w j - b*x j = 0 at hv
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right (w j) hba).trans
    (Nat.le_of_sub_eq_zero hv)) hb

lemma ray_of_thin [Nonempty I] (hw : Uniform B w d) (hp : 0<d) (ht : Thin B w)
    (hmin : ∀ x e, 0<e → Uniform B x e → used x ⊆ used w → d≤e) :
    Ray B w d := by
  refine ⟨hp,hw,?_⟩
  intro x e
  induction e using Nat.strong_induction_on generalizing x with
  | h e ih =>
    intro hs hx
    by_cases he : e=0
    · subst e
      rw [ht.eq_zero hw hp hx hs]
      exact ⟨0,by simp,by funext; simp [scaled]⟩
    have hde := hmin x e (by omega) hx hs
    have hle := ht.cmp hw hp hx hs hde
    obtain ⟨k,hk,hkx⟩ := ih (e-d) (by omega) (x-w) ((used_sub x w).trans hs) (hx.sub hw hle)
    refine ⟨k+1,?_,?_⟩
    · rw [Nat.add_mul, Nat.one_mul]
      omega
    · funext j
      have h := congrFun hkx j
      change x j - w j = k*w j at h
      change x j = (k+1)*w j
      rw [Nat.add_mul, Nat.one_mul, ← h, Nat.sub_add_cancel (hle j)]

lemma ray_within [Nonempty I] (hx : Uniform B x e) (hpos : 0<e) :
    ∃ w d, Ray B w d ∧ used w ⊆ used x := by
  classical
  let S : Set (Set J) := {s | s ⊆ used x ∧ ∃ y n, 0<n ∧ Uniform B y n ∧ used y=s}
  have hs : S.Nonempty := ⟨used x, Set.Subset.rfl, x, e, hpos, hx, rfl⟩
  obtain ⟨s, ⟨hsx, y,n,hp,hy,hys⟩, hsmin⟩ := (Set.toFinite S).exists_minimal hs
  let P : ℕ → Prop := fun d => 0<d ∧ ∃ w, Uniform B w d ∧ used w ⊆ s
  have hpw : ∃ d, P d := ⟨n,hp,y,hy,hys.subset⟩
  obtain ⟨hd,w,hw,hws⟩ := Nat.find_spec hpw
  refine ⟨w,Nat.find hpw,ray_of_thin hw hd ?_ ?_,hws.trans hsx⟩
  · intro z m hm hz hzw
    exact hws.trans (hsmin ⟨hzw.trans (hws.trans hsx),z,m,hm,hz,rfl⟩ (hzw.trans hws))
  · intro z m hm hz hzw
    exact Nat.find_min' hpw ⟨hm,z,hz,hzw.trans hws⟩

lemma Ray.dvd (h : Ray B w d) (hx : Uniform B x e) (hs : used x ⊆ used w) : d ∣ e := by
  obtain ⟨k,hk,_⟩ := h.2.2 x e hs hx
  exact ⟨k,hk.trans (Nat.mul_comm _ _)⟩

/-- There are only finitely many primitive rays, one per admissible support. -/
lemma rays_finite (B : I → J → ℕ) :
    {p : (J → ℕ) × ℕ | Ray B p.1 p.2}.Finite := by
  let S : Set ((J → ℕ) × ℕ) := {p | Ray B p.1 p.2}
  let f := fun p : (J → ℕ) × ℕ => used p.1
  apply (Set.toFinite (f '' S)).of_finite_image
  rintro ⟨x,d⟩ hx ⟨y,e⟩ hy h
  change Ray B x d at hx
  change Ray B y e at hy
  change used x = used y at h
  obtain ⟨k,hk,hyx⟩ := hx.2.2 y e h.ge hy.2.1
  have hde := Nat.dvd_antisymm (hx.dvd hy.2.1 h.ge) (hy.dvd hx.2.1 h.le)
  have hk1 : k=1 := Nat.mul_right_cancel hx.1 (by rw [← hk, Nat.one_mul, hde])
  subst k
  have hxy : y=x := by rw [hyx]; funext; simp [scaled]
  exact Prod.ext hxy.symm hde

/-- A bound for the degree of a smallest nonempty piece of degree divisible by d,
uniform over all d occurring as ray degrees. -/
def PacketBound (B : I → J → ℕ) (R : ℕ) : Prop :=
  ∀ {w : J → ℕ} {d : ℕ}, Ray B w d →
  ∀ {x : J → ℕ} {n : ℕ}, Uniform B x n → 0<n → d ∣ n →
    ∃ y ≤ x, ∃ m, 0<m ∧ m≤R ∧ d ∣ m ∧ Uniform B y m

lemma packet_bound [Nonempty I] (B : I → J → ℕ) : ∃ R, PacketBound B R := by
  let P := fun d : ℕ => {y : J → ℕ | ∃ m, 0<m ∧ d ∣ m ∧ Uniform B y m}
  let M := fun d : ℕ => {y : J → ℕ | Minimal (· ∈ P d) y}
  have hM (d : ℕ) : (M d).Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro x hx y hy hne hle
    exact hne (le_antisymm hle (hy.2 hx.1 hle))
  let D := Prod.snd '' {p : (J → ℕ) × ℕ | Ray B p.1 p.2}
  have hD : D.Finite := (rays_finite B).image Prod.snd
  have ht : (⋃ d ∈ D, M d).Finite := hD.biUnion (fun d _ => hM d)
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨R,hR⟩ := (ht.image (fun y => row B y i)).bddAbove
  refine ⟨R, ?_⟩
  intro w d hw x n hx hn hd
  obtain ⟨y,hy,hm⟩ := (Set.isPWO_of_wellQuasiOrderedLE (P d)).exists_le_minimal
    (show x ∈ P d from ⟨n,hn,hd,hx⟩)
  have hy' : y ∈ ⋃ d ∈ D, M d := Set.mem_iUnion.mpr
    ⟨d,Set.mem_iUnion.mpr ⟨(show d ∈ D from ⟨(w,d),hw,rfl⟩),hm⟩⟩
  obtain ⟨m,hp,hdiv,huy⟩ := hm.1
  exact ⟨y,hy,m,hp,hR ⟨y,hy',huy i⟩,hdiv,huy⟩

lemma pack_from_reserve {R : ℕ} (hr : PacketBound B R) (hw : Ray B w d)
    (hx : Uniform B x e) (hres : scaled R w ≤ x)
    (hde : d ∣ e) (hdn : d ∣ n) (hn : n≤e) : Split B x n := by
  induction n using Nat.strong_induction_on generalizing x e with
  | h n ih =>
    by_cases hsmall : n ≤ R*d
    · obtain ⟨k,hk⟩ := hdn
      rw [Nat.mul_comm] at hk
      have hkR := Nat.le_of_mul_le_mul_right (hk.ge.trans hsmall) hw.1
      rw [hk]
      exact ⟨scaled k w, (pointwise_mul hkR w).trans hres, hw.2.1.scale k⟩
    have hR : R ≤ R*d := Nat.le_mul_of_pos_right _ hw.1
    have hrx := hx.sub (hw.2.1.scale R) hres
    have hdR : d ∣ R*d := dvd_mul_left _ _
    obtain ⟨y,hy,m,hm,hmR,hdm,huy⟩ :=
      hr hw hrx (by omega) (Nat.dvd_sub hde hdR)
    have hyx := hy.trans (show x-scaled R w ≤ x from fun j => Nat.sub_le _ _)
    have hres' : scaled R w ≤ x-y := by
      intro j
      have hv := hy j
      have hu : scaled R w j ≤ x j := hres j
      change y j ≤ x j-scaled R w j at hv
      change scaled R w j ≤ x j-y j
      omega
    obtain ⟨z,hz,huz⟩ := ih (n-m) (by omega) (hx.sub huy hyx)
      hres' (Nat.dvd_sub hde hdm) (Nat.dvd_sub hdn hdm) (by omega)
    refine ⟨z+y,?_,?_⟩
    · intro j
      have h := hz j
      have hy' : y j ≤ x j := hyx j
      change z j ≤ x j - y j at h
      change z j + y j ≤ x j
      omega
    · have h := huz.add huy
      rwa [Nat.sub_add_cancel (show m≤n by omega)] at h

/-- Dickson's lemma on capped profiles. In a fixed truncation class a proper
increase of the common degree is supported entirely on large coordinates. -/
lemma large_reserve [Nonempty I] (B : I → J → ℕ) (R : ℕ) :
    ∃ C : ℕ, ∀ n > C, ∀ x, Uniform B x n →
      ∃ w d, Ray B w d ∧ scaled R w ≤ x := by
  classical
  let S := {p : (J → ℕ) × ℕ | Ray B p.1 p.2}
  have ht : (⋃ p ∈ S, Set.range (scaled R p.1)).Finite :=
    (rays_finite B).biUnion (fun p _ => Set.finite_range (scaled R p.1))
  obtain ⟨M,hM⟩ := ht.bddAbove
  let bad := fun n => ∃ x, Uniform B x n ∧ ¬ ∃ w d, Ray B w d ∧ scaled R w ≤ x
  let f := fun n => if h : bad n then Classical.choose h else 0
  have hf (n) (hn : bad n) :
      Uniform B (f n) n ∧ ¬ ∃ w d, Ray B w d ∧ scaled R w ≤ f n := by
    simp only [f, dite_eq_left hn]
    exact Classical.choose_spec hn
  let tag := fun n (j : J) => (⟨min (f n j) M, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (M+1))
  have hbad : {n | bad n}.Finite := by
    apply Set.Finite.of_finite_fibers tag (Set.toFinite _)
    intro a _
    let A := {n | bad n} ∩ tag ⁻¹' {a}
    have hinj : Set.InjOn f A := by
      intro i hi j hj hij
      exact le_antisymm
        ((hf i hi.1).1.le (hf j hj.1).1 hij.le)
        ((hf j hj.1).1.le (hf i hi.1).1 hij.ge)
    apply Set.Finite.of_finite_image _ hinj
    apply WellQuasiOrderedLE.finite_of_isAntichain
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hne hle
    obtain ⟨hui,_⟩ := hf i hi.1
    obtain ⟨huj,hno⟩ := hf j hj.1
    have hij : i < j := lt_of_le_of_ne (hui.le huj hle) (fun he => hne (congrArg f he))
    have heq : tag i = tag j := (show tag i = a from hi.2).trans (show tag j = a from hj.2).symm
    obtain ⟨w,d,hw,hs⟩ := ray_within (huj.sub hui hle) (Nat.sub_pos_of_lt hij)
    apply hno
    refine ⟨w,d,hw,?_⟩
    intro k
    by_cases hkw : 0 < w k
    · have hdiff : 0 < f j k - f i k := hs hkw
      have hcap : min (f i k) M = min (f j k) M := congrArg Fin.val (congrFun heq k)
      have hrm : scaled R w k ≤ M := hM (Set.mem_iUnion.mpr
        ⟨(w,d), Set.mem_iUnion.mpr ⟨hw, k, rfl⟩⟩)
      exact hrm.trans (by omega)
    · simp [scaled,Nat.eq_zero_of_not_pos hkw]
  obtain ⟨C,hC⟩ := hbad.bddAbove
  refine ⟨C,?_⟩
  intro n hn x hx
  by_contra he
  exact hn.not_ge (hC (show bad n from ⟨x,hx,he⟩))

/-- Exact equipartition for all sufficiently large multiples of twice
the common denominator, proved without analytic estimates. -/
theorem eventual_split [Nonempty I] (B : I → J → ℕ) :
    ∃ C : ℕ, ∀ n > C, (∀ w d, Ray B w d → d ∣ n) →
      ∀ x, Uniform B x (2*n) → Split B x n := by
  obtain ⟨R,hr⟩ := packet_bound B
  obtain ⟨C,hC⟩ := large_reserve B R
  refine ⟨C,?_⟩
  intro n hn hall x hx
  obtain ⟨w,d,hw,hres⟩ := hC (2*n) (by omega) x hx
  have hd := hall w d hw
  exact pack_from_reserve hr hw hx hres (dvd_mul_of_dvd_right hd 2) hd (by omega)

/-- The integral span on a support can be tested with signed multiplicities. -/
def Encodes (w : J → ℕ) (q : J → ℤ) : Prop := ∀ j, w j = 0 → q j = 0

def irow (B : I → J → ℕ) (q : J → ℤ) (i : I) : ℤ := ∑ j, (B i j : ℤ)*q j

def liftN (w : J → ℕ) : J → ℤ := fun j => w j

def times (a : ℤ) (q : J → ℤ) := fun j => a * q j

variable {q u v : J → ℤ}

omit [Fintype J] in
lemma enc_zero (w : J → ℕ) : Encodes w 0 := fun _ _ => rfl

omit [Fintype J] in
lemma enc_self (w : J → ℕ) : Encodes w (liftN w) := by
  intro j hj
  simp [liftN,hj]

omit [Fintype J] in
lemma enc_of_used (h : used x ⊆ used w) : Encodes w (liftN x) := by
  intro j hj
  have hz : x j = 0 := Nat.eq_zero_of_not_pos fun hn =>
    (Nat.ne_of_gt (show 0<w j from h hn)) hj
  simp [liftN,hz]

omit [Fintype J] in
lemma Encodes.add (hu : Encodes w u) (hv : Encodes w v) : Encodes w (u+v) := by
  intro j hj
  rw [Pi.add_apply,hu j hj,hv j hj,add_zero]

omit [Fintype J] in
lemma Encodes.sub (hu : Encodes w u) (hv : Encodes w v) : Encodes w (u-v) := by
  intro j hj
  rw [Pi.sub_apply,hu j hj,hv j hj,sub_zero]

omit [Fintype J] in
lemma Encodes.mul (hu : Encodes w u) (a : ℤ) : Encodes w (times a u) := by
  intro j hj
  simp [times,hu j hj]

lemma irow_lift (B : I → J → ℕ) (w : J → ℕ) (i : I) :
    irow B (liftN w) i = (row B w i : ℤ) := by simp [irow,liftN,row,Nat.cast_sum]

lemma irow_add (B : I → J → ℕ) (u v : J → ℤ) (i : I) :
    irow B (u+v) i = irow B u i + irow B v i := by
  simp [irow, mul_add, Finset.sum_add_distrib]

lemma irow_sub (B : I → J → ℕ) (u v : J → ℤ) (i : I) :
    irow B (u-v) i = irow B u i - irow B v i := by
  simp [irow, mul_sub, Finset.sum_sub_distrib]

lemma irow_times (B : I → J → ℕ) (a : ℤ) (q : J → ℤ) (i : I) :
    irow B (times a q) i = a * irow B q i := by
  unfold irow times
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => mul_left_comm _ _ _)

lemma max_shift (hq : Encodes w q) :
    ∃ C : ℕ, ∀ k ≥ C, ∃ x : J → ℕ, used x ⊆ used w ∧
      liftN x = q + times (k:ℤ) (liftN w) := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun j => (-(q j)).toNat)).bddAbove
  refine ⟨C,?_⟩
  intro k hk
  let z := q + times (k:ℤ) (liftN w)
  have hz : Encodes w z := hq.add ((enc_self w).mul _)
  have hn : ∀ j, 0 ≤ z j := by
    intro j
    by_cases hj : w j=0
    · rw [hz j hj]
    · have hh : -q j ≤ (k:ℤ) := Int.toNat_le.mp ((hC (Set.mem_range_self j)).trans hk)
      have hm : (k:ℤ) ≤ (k:ℤ) * (w j:ℤ) :=
        le_mul_of_one_le_right (by omega) (by omega)
      change 0 ≤ q j + (k:ℤ) * (w j:ℤ)
      omega
  refine ⟨fun j => (z j).toNat,?_,?_⟩
  · intro j hj
    change 0 < (z j).toNat at hj
    exact Nat.pos_of_ne_zero fun hj' => by rw [hz j hj'] at hj; omega
  · exact funext fun j => Int.toNat_of_nonneg (hn j)

lemma Ray.signed_dvd (hw : Ray B w d) (hq : Encodes w q)
    (hr : ∀ i, irow B q i = (n:ℤ)) : d ∣ n := by
  obtain ⟨C,hC⟩ := max_shift hq
  obtain ⟨x,hx,he⟩ := hC C le_rfl
  have hu : Uniform B x (n+C*d) := by
    intro i
    apply Nat.cast_injective (R:=ℤ)
    rw [← irow_lift,he,irow_add,hr i,irow_times,irow_lift,hw.2.1 i]
    simp
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left _ _)).mpr (hw.dvd hu hx)

def err (B : I → J → ℕ) (n : ℕ) (q : J → ℤ) (i : I) : ℤ := (n:ℤ) - irow B q i

def active (r : I → ℤ) : Set I := {i | r i ≠ 0}

/-- If a correction can be attained then so can its reflected multiple.
This makes the two-sided extremal pivot available without Smith forms. -/
lemma reflected (hw : Ray B w d) (hq : Encodes w q) (n : ℕ) :
    ∃ z, Encodes w z ∧ ∀ i, err B n z i = (1-(d:ℤ)) * err B n q i := by
  refine ⟨times (1-(d:ℤ)) q + times n (liftN w), (hq.mul _).add ((enc_self w).mul _),?_⟩
  intro i
  unfold err
  rw [irow_add, irow_times, irow_times, irow_lift, hw.2.1 i]
  ring

/-- Each coordinate is between zero and its endpoint, including the endpoints. -/
def Box (t r : I → ℤ) : Prop := ∀ i, min 0 (r i) ≤ t i ∧ t i ≤ max 0 (r i)

lemma least_pos {α : Type} (P : α → Prop) (f : α → ℤ) (h : ∃ x, P x ∧ 0 < f x) :
    ∃ x, P x ∧ 0 < f x ∧ ∀ y, P y → 0 < f y → f x ≤ f y := by
  classical
  let D (k : ℕ) := ∃ x, P x ∧ 0 < f x ∧ (f x).toNat = k
  obtain ⟨z,hz,hzp⟩ := h
  have hd : ∃ k, D k := ⟨_,z,hz,hzp,rfl⟩
  obtain ⟨x,hx,hxp,hxe⟩ := Nat.find_spec hd
  refine ⟨x,hx,hxp,?_⟩
  intro y hy hyp
  have hxy : Nat.find hd ≤ (f y).toNat := Nat.find_min' hd ⟨y,hy,hyp,rfl⟩
  omega

/-- Finite signed correction: the doubled target has a representative whose
coordinate box misses the entire one-target coset. -/
lemma empty_box [Finite I] (hw : Ray B w d) (hd : ¬d ∣ n) :
    ∃ q, Encodes w q ∧ ∀ z, Encodes w z → ¬ Box (err B n z) (err B (2*n) q) := by
  classical
  let D : Set (Set I) := {S | ∃ q, Encodes w q ∧ active (err B n q) = S}
  have hne : D.Nonempty := ⟨_, 0, enc_zero w, rfl⟩
  obtain ⟨S,⟨q,hq,heq⟩,hS⟩ := (Set.toFinite D).exists_minimal hne
  have hsne : S.Nonempty := by
    by_contra h
    apply hd
    apply hw.signed_dvd hq
    intro i
    have hz : err B n q i = 0 := by
      by_contra hne'
      exact h ⟨i,heq.subset hne'⟩
    unfold err at hz
    omega
  obtain ⟨j,hj⟩ := hsne
  let P := fun z => Encodes w z ∧ active (err B n z) ⊆ S
  let f := fun z => err B n z j
  have nozero (z) (hz : P z) : f z ≠ 0 :=
    hS (show active (err B n z) ∈ D from ⟨z,hz.1,rfl⟩) hz.2 hj
  have hq' : P q := ⟨hq,heq.subset⟩
  obtain ⟨u,hu,heu⟩ := reflected hw hq n
  have hu' : P u := by
    refine ⟨hu,?_⟩
    intro i h
    apply heq.subset
    change err B n u i ≠ 0 at h
    rw [heu i] at h
    exact fun he => h (by rw [he, mul_zero])
  have hd' : 1-(d:ℤ)<0 := by
    have h1 : d ≠ 1 := by rintro rfl; exact hd (Nat.one_dvd _)
    have hp := hw.1
    omega
  have hfu : f u = (1-(d:ℤ)) * f q := heu j
  have hps : (∃ x, P x ∧ 0 < f x) ∧ ∃ y, P y ∧ 0 < - f y := by
    rcases lt_or_gt_of_ne (nozero q hq') with hn|hp
    · exact ⟨⟨u,hu',hfu.symm ▸ Int.mul_pos_of_neg_of_neg hd' hn⟩,⟨q,hq',by omega⟩⟩
    · have hneg : f u < 0 := by rw [hfu]; exact Int.mul_neg_of_neg_of_pos hd' hp
      exact ⟨⟨q,hq',hp⟩,⟨u,hu',by omega⟩⟩
  obtain ⟨x,hx,hpx,hmin⟩ := least_pos P f hps.1
  obtain ⟨y,hy,hpy,hmax⟩ := least_pos P (fun z => -f z) hps.2
  have add (i : I) : err B (2*n) (x+y) i = err B n x i + err B n y i := by
    unfold err
    rw [irow_add,Nat.cast_mul,Nat.cast_ofNat]
    omega
  refine ⟨x+y,hx.1.add hy.1,?_⟩
  intro z hz hbox
  have hpz : P z := by
    refine ⟨hz,?_⟩
    intro i hi
    change err B n z i ≠ 0 at hi
    by_contra hni
    have h0x : err B n x i = 0 := by
      by_contra h
      exact hni (hx.2 h)
    have h0y : err B n y i = 0 := by
      by_contra h
      exact hni (hy.2 h)
    have h := hbox i
    rw [add i, h0x, h0y] at h
    omega
  have ht := hbox j
  rw [add j] at ht
  change min 0 (f x + f y) ≤ f z ∧ f z ≤ max 0 (f x+f y) at ht
  rcases lt_or_gt_of_ne (nozero z hpz) with hn|hp
  · have h := hmax z hpz (by omega)
    omega
  · have h := hmin z hpz hp
    omega

def Binary (B : I → J → ℕ) : Prop := ∀ i j, B i j ≤ 1

/-- A complete pattern system contains every binary incidence vector. -/
def Complete (B : I → J → ℕ) : Prop :=
  ∀ p : I → ℕ, (∀ i, p i ≤ 1) → ∃ j, ∀ i, B i j = p i

omit [Fintype J] in
lemma le_add_decompose (h : x ≤ w+y) :
    ∃ u ≤ w, ∃ v ≤ y, x = u+v := by
  let u := fun j => min (w j) (x j)
  refine ⟨u,fun j => min_le_left _ _,x-u,?_,?_⟩
  · intro j
    have hi : x j ≤ w j + y j := h j
    change x j - min (w j) (x j) ≤ y j
    omega
  · funext j
    change x j = min (w j) (x j) + (x j-min (w j) (x j))
    omega

/-- A binary exceptional profile realizes r modulo the columns of w, with
every subprofile accounted for in the coordinate box. -/
def Realizes (B : I → J → ℕ) (w : J → ℕ) (r : I → ℤ) : Prop :=
  ∃ x : J → ℕ, ∃ q, Encodes w q ∧
    (∀ i, (row B x i:ℤ) = irow B q i + r i) ∧
    ∀ z ≤ x, ∃ v, Encodes w v ∧ Box (fun i => (row B z i : ℤ) - irow B v i) r

lemma realizes_zero (B : I → J → ℕ) (w : J → ℕ) : Realizes B w 0 := by
  refine ⟨0,0,enc_zero w,?_,?_⟩
  · simp [row,irow]
  intro z hz
  have he : z=0 := funext fun j => Nat.eq_zero_of_le_zero (hz j)
  subst z
  exact ⟨0,enc_zero w,by simp [Box,irow]⟩

lemma Realizes.disjoint_add {r t : I → ℤ} (h : Realizes B w r) (g : Realizes B w t)
    (ho : ∀ i, r i = 0 ∨ t i = 0) : Realizes B w (r+t) := by
  obtain ⟨x,q,hq,he,hpart⟩ := h
  obtain ⟨y,u,hu,hf,hpart'⟩ := g
  refine ⟨x+y,q+u,hq.add hu,?_,?_⟩
  · intro i
    rw [row_add,Nat.cast_add,irow_add,he i,hf i,Pi.add_apply]
    omega
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := le_add_decompose hz
  obtain ⟨v,hv,hv'⟩ := hpart a ha
  obtain ⟨p,hp,hp'⟩ := hpart' b hb
  refine ⟨v+p,hv.add hp,?_⟩
  intro i
  have ht := hv' i
  have hr := hp' i
  dsimp only at ht hr
  simp only [Pi.add_apply,row_add,Nat.cast_add,irow_add]
  rcases ho i with h|h <;> omega

def copies [DecidableEq J] (j : J) (a : ℕ) : J → ℕ :=
  fun k => if k=j then a else 0

lemma row_copies [DecidableEq J] (B : I → J → ℕ) (j : J) (a : ℕ) (i : I) :
    row B (copies j a) i = B i j * a := by
  simp [row,copies,mul_ite]

omit [Fintype J] in
lemma sub_copies [DecidableEq J] {j : J} (h : x ≤ copies j n) :
    ∃ k ≤ n, x = copies j k := by
  refine ⟨x j, ?_,?_⟩
  · simpa [copies] using h j
  funext i
  by_cases hi : i=j
  · simp [copies,hi]
  · have hz : x i ≤ 0 := by simpa [copies,hi] using h i
    simp [copies,hi,Nat.eq_zero_of_le_zero hz]

omit [Fintype J] in
lemma enc_copies [DecidableEq J] {j : J} (hj : 0 < w j) (n : ℕ) :
    Encodes w (liftN (copies j n)) := by
  intro k hk
  have hne : k ≠ j := by rintro rfl; omega
  simp [liftN,copies,hne]

lemma cover_at (hw : Ray B w d) (hb : Binary B) (i : I) :
    ∃ j, 0 < w j ∧ B i j = 1 := by
  by_contra h
  have he : row B w i = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : 0 < w j
    · have h1 : B i j ≠ 1 := fun he => h ⟨j,hj,he⟩
      have h0 : B i j=0 := by have := hb i j; omega
      rw [h0,zero_mul]
    · rw [Nat.eq_zero_of_not_pos hj,mul_zero]
  rw [hw.2.1 i] at he
  exact hw.1.ne' he

lemma realizes_axis [DecidableEq I] (hw : Ray B w d) (hb : Binary B)
    (hc : Complete B) (i : I) (a : ℤ) :
    Realizes B w (fun k => if k=i then a else 0) := by
  classical
  by_cases ha : 0 ≤ a
  · obtain ⟨j,hj⟩ := hc (fun k => if k=i then 1 else 0) (by intro k; split <;> omega)
    refine ⟨copies j a.toNat,0,enc_zero w,?_,?_⟩
    · intro k
      rw [row_copies,hj]
      by_cases h : k=i <;> simp [h,irow,Int.toNat_of_nonneg ha]
    intro z hz
    obtain ⟨m,hm,rfl⟩ := sub_copies hz
    refine ⟨0,enc_zero w,?_⟩
    intro k
    by_cases h : k=i
    · subst k
      simp [row_copies,hj,irow]
      omega
    · simp [row_copies,hj,irow,h]
  obtain ⟨l,hl,hl'⟩ := cover_at hw hb i
  obtain ⟨j,hj⟩ := hc (fun k => if k=i then 0 else B k l)
    (by intro k; split; exact Nat.zero_le _; exact hb k l)
  let n := (-a).toNat
  have hn : (n:ℤ) = -a := Int.toNat_of_nonneg (by omega)
  refine ⟨copies j n,liftN (copies l n),enc_copies hl n,?_,?_⟩
  · intro k
    rw [irow_lift,row_copies,row_copies,hj]
    by_cases h : k=i
    · subst k
      simp [hl',hn]
    · simp [h]
  intro z hz
  obtain ⟨m,hm,rfl⟩ := sub_copies hz
  refine ⟨liftN (copies l m),enc_copies hl m,?_⟩
  intro k
  by_cases h : k=i
  · subst k
    simp [row_copies,hj,irow_lift,hl']
    omega
  · simp [row_copies,hj,irow_lift,h]

lemma realizes_all [Fintype I] (hw : Ray B w d) (hb : Binary B)
    (hc : Complete B) (r : I → ℤ) : Realizes B w r := by
  classical
  have aux (S : Finset I) : Realizes B w (fun i => if i ∈ S then r i else 0) := by
    induction S using Finset.induction_on with
    | empty => simp; exact realizes_zero B w
    | @insert i S hi ih =>
      have h := (realizes_axis hw hb hc i (r i)).disjoint_add ih (by
        intro k
        by_cases hk : k=i
        · right; simp [hk,hi]
        · left; simp [hk])
      convert h using 1
      funext k
      by_cases hk : k=i <;> simp [hk,hi]
  simpa using aux Finset.univ

/-- A missed ray denominator yields obstructions through the entire
sufficiently large arithmetic progression in that residue class. -/
lemma failed_progression [Fintype I] (hw : Ray B w d) (hb : Binary B)
    (hc : Complete B) (hd : ¬ d ∣ n) :
    ∃ C : ℕ, ∀ k ≥ C, ∃ y, Uniform B y (2*(n+k*d)) ∧ ¬Split B y (n+k*d) := by
  obtain ⟨q,hq,hbox⟩ := empty_box hw hd
  obtain ⟨x,u,hu,he,hpart⟩ := realizes_all hw hb hc (err B (2*n) q)
  obtain ⟨C,hC⟩ := max_shift (hq.sub hu)
  refine ⟨C,?_⟩
  intro k hk
  obtain ⟨y,hy,hy'⟩ := hC (2*k) (by omega)
  refine ⟨x+y,?_,?_⟩
  · intro i
    apply Nat.cast_injective (R:=ℤ)
    rw [row_add,Nat.cast_add,he i,← irow_lift B y i,hy',irow_add,irow_sub,
      irow_times,irow_lift,hw.2.1 i]
    unfold err
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
    ring
  rintro ⟨z,hz,huz⟩
  obtain ⟨a,ha,b,hb',rfl⟩ := le_add_decompose hz
  obtain ⟨v,hv,hv'⟩ := hpart a ha
  have hbw := enc_of_used ((used_le hb').trans hy)
  apply hbox _ ((hv.add hbw).sub ((enc_self w).mul (k:ℤ)))
  intro i
  have hi := hv' i
  dsimp only at hi
  have hz' := huz i
  rw [row_add] at hz'
  have ha' := congrArg (Nat.cast : ℕ → ℤ) hz'
  simp only [Nat.cast_add,Nat.cast_mul] at ha'
  unfold err at *
  rw [irow_sub,irow_add,irow_times,irow_lift,irow_lift,hw.2.1 i]
  have ht : (n:ℤ) - (irow B v i + (row B b i:ℤ) - (k:ℤ)*d) =
      (row B a i:ℤ) - irow B v i := by omega
  rwa [ht]

lemma bounded_threshold {α : Type} {S : Set α} (hf : S.Finite) (P : α → ℕ → Prop)
    (h : ∀ a ∈ S, ∃ C, ∀ n > C, P a n) :
    ∃ C, ∀ a ∈ S, ∀ n > C, P a n := by
  classical
  induction S, hf using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a T hnot hfin ih =>
    obtain ⟨c,hc⟩ := h a (Set.mem_insert _ _)
    obtain ⟨d,hd⟩ := ih (fun b hb => h b (Set.mem_insert_of_mem _ hb))
    refine ⟨max c d,?_⟩
    intro b hb n hn
    rcases Set.mem_insert_iff.mp hb with rfl | hb
    · exact hc n (by omega)
    · exact hd b hb n (by omega)

lemma failed_multiples [Fintype I] (hw : Ray B w d) (hb : Binary B)
    (hc : Complete B) :
    ∃ C, ∀ n > C, ¬d ∣ n → ∃ y, Uniform B y (2*n) ∧ ¬Split B y n := by
  let S : Set (Fin d) := Set.univ
  let P := fun (r : Fin d) (k : ℕ) =>
    ¬d ∣ r.val → ∃ y, Uniform B y (2*(r.val+k*d)) ∧ ¬Split B y (r.val+k*d)
  have h (r : Fin d) (_ : r ∈ S) : ∃ c, ∀ k > c, P r k := by
    by_cases hd : d ∣ r.val
    · exact ⟨0,fun _ _ hnd => (hnd hd).elim⟩
    obtain ⟨c,hc'⟩ := failed_progression hw hb hc hd
    exact ⟨c,fun k hk _ => hc' k hk.le⟩
  obtain ⟨C,hC⟩ := bounded_threshold (Set.toFinite S) P h
  refine ⟨(C+1)*d,?_⟩
  intro n hn hd
  have hdiv : C < n/d := by
    have hh : C+1 ≤ n/d := (Nat.le_div_iff_mul_le hw.1).mpr hn.le
    omega
  have hnd : ¬ d ∣ n%d := fun h => hd ((Nat.dvd_mod_iff (dvd_refl d)).mp h)
  have he := hC ⟨n%d,Nat.mod_lt n hw.1⟩ (Set.mem_univ _) (n/d) hdiv hnd
  have hn' : n%d+n/d*d=n := by rw [Nat.mul_comm (n/d) d,Nat.mod_add_div]
  change ∃ y, Uniform B y (2*(n%d+n/d*d)) ∧ ¬Split B y (n%d+n/d*d) at he
  rwa [hn'] at he

/-- The arithmetic criterion for a fixed complete binary system, valid once
the common target degree exceeds a bound depending only on its row set. -/
theorem eventual_criterion [Fintype I] [Nonempty I] (hb : Binary B)
    (hc : Complete B) :
    ∃ C, ∀ n > C, (∀ x, Uniform B x (2*n) → Split B x n) ↔
      (∀ w d, Ray B w d → d ∣ n) := by
  let P := fun (p : (J → ℕ) × ℕ) (n : ℕ) =>
    ¬p.2 ∣ n → ∃ y, Uniform B y (2*n) ∧ ¬Split B y n
  obtain ⟨D,hD⟩ := bounded_threshold (rays_finite B) P
    (fun _ h => failed_multiples h hb hc)
  obtain ⟨E,hE⟩ := eventual_split B
  refine ⟨max D E,?_⟩
  intro n hn
  refine ⟨?_,hE n (by omega)⟩
  intro hall w d hw
  by_contra h
  obtain ⟨x,hx,hno⟩ := hD (w,d) hw n (by omega) h
  exact hno (hall x hx)

/-- The canonical binary matrix has one column per possible vertex type. -/
def incidence (I : Type) (i : I) (v : I → Bool) : ℕ := if v i then 1 else 0

lemma binary_incidence (I : Type) : Binary (incidence I) := by
  intro i v
  unfold incidence
  split <;> omega

lemma complete_incidence (I : Type) : Complete (incidence I) := by
  intro p h
  refine ⟨fun i => decide (p i = 1), ?_⟩
  intro i
  have hp := h i
  simp [incidence]
  split <;> omega

theorem fixed_rows (s : ℕ) [NeZero s] :
    ∃ C, ∀ n > C, (∀ x, Uniform (incidence (Fin s)) x (2*n) →
      Split (incidence (Fin s)) x n) ↔
      (∀ w d, Ray (incidence (Fin s)) w d → d ∣ n) :=
  eventual_criterion (binary_incidence _) (complete_incidence _)

/-- A nonnegative rational solution supported on the selected columns.
For a complete matrix, selecting columns gives an arbitrary binary system
without repetitions. -/
def Solution (B : I → J → ℕ) (S : Set J) (p : J → ℚ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ (∀ j, j ∉ S → p j = 0) ∧ ∀ i, ∑ j, (B i j : ℚ) * p j = 1

def Clears (p : J → ℚ) (d : ℕ) : Prop := ∃ w : J → ℕ, ∀ j, (w j : ℚ) = (d:ℚ)*p j

def ExactDenominator (B : I → J → ℕ) (d : ℕ) : Prop :=
  0 < d ∧ ∃ S p, Solution B S p ∧ (∀ z, Solution B S z → z=p) ∧
    Clears p d ∧ ∀ n, Clears p n → d ∣ n

variable {p : J → ℚ} {S : Set J}

lemma clear_all (hp : ∀ j, 0 ≤ p j) : ∃ d, 0 < d ∧ Clears p d := by
  classical
  let d := ∏ j, (p j).den
  have hd : 0 < d := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
    (fun j _ => (p j).den_ne_zero))
  have aux (j : J) : ∃ m : ℕ, (m : ℚ) = (d : ℚ)*p j := by
    have hdj : (p j).den ∣ d := Finset.dvd_prod_of_mem (fun j => (p j).den) (Finset.mem_univ j)
    obtain ⟨k,hk⟩ := hdj
    refine ⟨k*(p j).num.toNat,?_⟩
    have hn := Rat.num_nonneg.mpr (hp j)
    have hne : ((p j).num.toNat : ℚ) = ((p j).num : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
    rw [hk,Nat.cast_mul,Nat.cast_mul,hne,mul_comm (↑(p j).den:ℚ), mul_assoc,Rat.den_mul_eq_num]
  exact ⟨d,hd,fun j => Classical.choose (aux j),fun j => Classical.choose_spec (aux j)⟩

lemma support_of_clear (hp : Solution B S p) (he : ∀ j, (w j:ℚ) = (d:ℚ)*p j) :
    used w ⊆ S := by
  intro j hj
  change 0<w j at hj
  by_contra hn
  have hz := he j
  rw [hp.2.1 j hn, mul_zero] at hz
  exact (Nat.cast_pos.mpr hj : (0:ℚ)<w j).ne' hz

lemma uniform_of_clear (hp : Solution B S p) (he : ∀ j, (w j:ℚ) = (d:ℚ)*p j) :
    Uniform B w d := by
  intro i
  apply Nat.cast_injective (R:=ℚ)
  unfold row
  rw [Nat.cast_sum]
  calc
    _ = ∑ j, (d:ℚ)*((B i j:ℚ)*p j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Nat.cast_mul,he j,mul_left_comm]
    _ = (d:ℚ) := by rw [← Finset.mul_sum, hp.2.2 i, mul_one]

def normed (x : J → ℕ) (d : ℕ) (j : J) : ℚ := (x j:ℚ)/d

omit [Fintype J] in
lemma clear_normed (x : J → ℕ) (hd : 0<d) (j : J) :
    (x j:ℚ) = (d:ℚ)*normed x d j :=
  (mul_div_cancel₀ _ (Nat.cast_pos.mpr hd).ne').symm

lemma solution_of_uniform (hx : Uniform B x d) (hd : 0<d) (hs : used x ⊆ S) :
    Solution B S (normed x d) := by
  refine ⟨fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),?_,?_⟩
  · intro j hj
    have h0 := Nat.eq_zero_of_not_pos (show ¬0<x j from fun h => hj (hs h))
    simp [normed,h0]
  intro i
  have h : (d:ℚ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  apply mul_left_cancel₀ h
  rw [Finset.mul_sum,mul_one]
  calc
    _ = ∑ j, ((B i j * x j : ℕ):ℚ) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_left_comm, ← clear_normed x hd, Nat.cast_mul]
    _ = (d:ℚ) := by rw [← Nat.cast_sum, show (∑ j, B i j*x j) = d from hx i]

lemma Ray.exact_denominator (hw : Ray B w d) : ExactDenominator B d := by
  have hu := solution_of_uniform hw.2.1 hw.1 Set.Subset.rfl
  refine ⟨hw.1,used w,normed w d,hu,?_,⟨w,clear_normed w hw.1⟩,?_⟩
  · intro z hz
    obtain ⟨e,he,x,heq⟩ := clear_all hz.1
    obtain ⟨k,hke,hkx⟩ := hw.2.2 x e (support_of_clear hz heq) (uniform_of_clear hz heq)
    funext j
    apply mul_left_cancel₀ (show (e:ℚ)≠0 from (Nat.cast_pos.mpr he).ne')
    rw [← heq j,hke,hkx]
    unfold scaled
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,← clear_normed w hw.1]
  · rintro e ⟨x,hx⟩
    exact hw.dvd (uniform_of_clear hu hx) (support_of_clear hu hx)

lemma ExactDenominator.exists_ray (he : ExactDenominator B d) : ∃ w, Ray B w d := by
  obtain ⟨hd,S,p,hp,huniq,⟨w,hw⟩,hdiv⟩ := he
  have hu := uniform_of_clear hp hw
  have hs := support_of_clear hp hw
  refine ⟨w,hd,hu,?_⟩
  intro x e hsub hx
  have hsum : used (x+w) ⊆ S := by
    intro j hj
    apply hs
    change 0 < x j + w j at hj
    by_cases h : 0<x j
    · exact hsub h
    · change 0<w j
      omega
  have hpos : 0<e+d := by omega
  have heq := huniq _ (solution_of_uniform (hx.add hu) hpos hsum)
  have hxe (j : J) : (x j:ℚ) = (e:ℚ)*p j := by
    have hz := clear_normed (x+w) hpos j
    rw [heq,Pi.add_apply,Nat.cast_add,Nat.cast_add,hw j,add_mul] at hz
    exact add_right_cancel hz
  obtain ⟨k,hk⟩ := hdiv e ⟨x,hxe⟩
  rw [Nat.mul_comm] at hk
  refine ⟨k,hk,?_⟩
  funext j
  apply Nat.cast_injective (R:=ℚ)
  unfold scaled
  rw [hxe j,hk,Nat.cast_mul,Nat.cast_mul,mul_assoc,hw j]

theorem ray_iff_denominator (B : I → J → ℕ) (d : ℕ) :
    (∃ w, Ray B w d) ↔ ExactDenominator B d :=
  ⟨fun ⟨_,h⟩ => h.exact_denominator, ExactDenominator.exists_ray⟩

/-- For any fixed number of rows, exact eventual characterization of
binary incidence equipartitions by denominators of unique nonnegative
rational solutions on selections of columns. -/
theorem criterion_rational (s : ℕ) [NeZero s] :
    ∃ C, ∀ n > C, (∀ x, Uniform (incidence (Fin s)) x (2*n) →
      Split (incidence (Fin s)) x n) ↔
      (∀ d, ExactDenominator (incidence (Fin s)) d → d ∣ n) := by
  obtain ⟨C,hC⟩ := fixed_rows s
  refine ⟨C,?_⟩
  intro n hn
  rw [hC n hn]
  constructor
  · intro h d hd
    obtain ⟨w,hw⟩ := hd.exists_ray
    exact h w d hw
  · intro h w d hw
    exact h d hw.exact_denominator

section Coloring
variable {V : Type} [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Every family of 2n-element edges indexed by I on a finite vertex set
admits a red subset with exactly n vertices in each edge. Repeated rows
are allowed, so the family has at most |I| distinct edges. -/
def AllBalanced (I : Type) (n : ℕ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (U : Finset V) (E : I → Finset V),
    (∀ i, E i ⊆ U) → (∀ i, (E i).card=2*n) →
      ∃ R ⊆ U, ∀ i, (R ∩ E i).card=n

def counts (p : V → I → Bool) (U : Finset V) (j : I → Bool) :=
  (U.filter (fun v => p v = j)).card

omit [DecidableEq V] in
lemma row_counts (p : V → I → Bool) (U : Finset V) (i : I) :
    row (incidence I) (counts p U) i = (U.filter (fun v => p v i = true)).card := by
  unfold row counts
  simp only [Finset.card_filter,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_ite_eq _ _ (fun j => incidence I i j), ite_eq_left (Finset.mem_univ _)]
  rfl

omit [DecidableEq V] [DecidableEq I] in
lemma counts_mono (p : V → I → Bool) {R U : Finset V} (hr : R ⊆ U) :
    counts p R ≤ counts p U :=
  fun _ => Finset.card_le_card (Finset.filter_subset_filter _ hr)

lemma select_counts (p : V → I → Bool) (U : Finset V) {y : (I → Bool) → ℕ}
    (hy : y ≤ counts p U) : ∃ R ⊆ U, counts p R = y := by
  classical
  let T := fun j => U.filter (fun v => p v = j)
  have h (j) : ∃ R ⊆ T j, R.card = y j := Finset.exists_subset_card_eq (hy j)
  let C := fun j => Classical.choose (h j)
  have hc (j) : C j ⊆ T j ∧ (C j).card = y j := Classical.choose_spec (h j)
  have hmem (j) {v : V} (hv : v ∈ C j) : v ∈ U ∧ p v = j :=
    Finset.mem_filter.mp ((hc j).1 hv)
  let R := Finset.univ.biUnion C
  refine ⟨R,?_,?_⟩
  · intro v hv
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hv
    exact (hmem j hj).1
  funext j
  have he : R.filter (fun v => p v = j) = C j := by
    ext v
    constructor
    · intro hv
      obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hv
      obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hu
      rwa [← hp,(hmem k hk).2]
    · intro hv
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hv⟩,(hmem j hv).2⟩
  exact (congrArg Finset.card he).trans (hc j).2

lemma allBalanced_of_incidence
    (h : ∀ x, Uniform (incidence I) x (2*n) → Split (incidence I) x n) :
    AllBalanced I n := by
  intro V _ U E hU hE
  let p := fun (v : V) i => decide (v ∈ E i)
  have hrow (R : Finset V) (i : I) : row (incidence I) (counts p R) i = (R ∩ E i).card := by
    rw [row_counts]
    congr 1
  have he : Uniform (incidence I) (counts p U) (2*n) := by
    intro i
    rw [hrow, Finset.inter_eq_right.mpr (hU i), hE i]
  obtain ⟨y,hy,huy⟩ := h _ he
  obtain ⟨R,hR,rfl⟩ := select_counts p U hy
  exact ⟨R,hR,fun i => (hrow R i).symm.trans (huy i)⟩

lemma incidence_of_allBalanced (h : AllBalanced I n) (x : (I → Bool) → ℕ)
    (hx : Uniform (incidence I) x (2*n)) : Split (incidence I) x n := by
  classical
  let V := (I → Bool) × ℕ
  let U : Finset V := Finset.univ.biUnion (fun j =>
    (Finset.range (x j)).image (fun k => (j,k)))
  let p : V → I → Bool := Prod.fst
  have hu : counts p U = x := by
    funext j
    have hset : U.filter (fun v => p v = j) = (Finset.range (x j)).image (fun k => (j,k)) := by
      ext v
      rcases v with ⟨l,k⟩
      simp [p,U]
      constructor
      · rintro ⟨⟨a,b,hb,e⟩,rfl⟩
        cases e
        exact ⟨_,hb,rfl⟩
      · rintro ⟨w,h,e⟩
        cases e
        exact ⟨⟨_,_,h,rfl⟩,rfl⟩
    unfold counts
    rw [hset,Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),Finset.card_range]
  let E := fun i => U.filter (fun v => p v i = true)
  have hU (i) : E i ⊆ U := Finset.filter_subset _ _
  have hE (i) : (E i).card = 2*n := by
    unfold E
    rw [← row_counts,hu,hx i]
  obtain ⟨R,hR,hr⟩ := h V U E hU hE
  refine ⟨counts p R, (counts_mono p hR).trans hu.le,?_⟩
  intro i
  have hfilter : R.filter (fun v => p v i = true) = R ∩ E i := by
    ext v
    simp [E]
    exact fun hv _ => hR hv
  rw [row_counts,hfilter,hr i]

end Coloring

/-- For each positive s and all sufficiently large n, every hypergraph with
edges of size 2n and at most s edges has a balanced two-colouring iff
every exact denominator from s binary equations divides n. -/
theorem eventual_positive_discrepancy (s : ℕ) [NeZero s] :
    ∃ C, ∀ n > C, AllBalanced (Fin s) n ↔
      (∀ d, ExactDenominator (incidence (Fin s)) d → d ∣ n) := by
  obtain ⟨C,hC⟩ := criterion_rational s
  refine ⟨C, ?_⟩
  intro n hn
  exact (Iff.intro incidence_of_allBalanced allBalanced_of_incidence).trans (hC n hn)

/-! Explicit size estimates for packing. We keep only the number of
available pieces of each degree. A stack is obtainable if each choice
of subcounts can be realized by a subprofile. -/
section Packing

variable {M a b k : ℕ} {c c' : ℕ → ℕ}

def mass (M : ℕ) (c : ℕ → ℕ) := ∑ b ∈ Finset.range (M+1), b*c b

def tri (M : ℕ) := ∑ b ∈ Finset.range (M+1), b

def coins (a k : ℕ) (b : ℕ) := if b=a then k else 0

lemma mass_zero (M : ℕ) : mass M 0 = 0 := by simp [mass]

lemma mass_add (M : ℕ) (c c' : ℕ → ℕ) :
    mass M (c+c') = mass M c + mass M c' := by
  simp [mass,Nat.mul_add, Finset.sum_add_distrib]

lemma mass_coins (ha : a ≤ M) (k : ℕ) : mass M (coins a k) = a*k := by
  simp [mass,coins,mul_ite, Finset.sum_ite_eq', Nat.lt_succ_of_le ha]

lemma coins_le (h : k ≤ c a) : coins a k ≤ c := by
  intro b
  by_cases hb : b=a
  · simpa [coins,hb] using h
  · simp [coins,hb]

lemma choice_coins (h : c ≤ coins a k) : ∃ l ≤ k, c=coins a l := by
  refine ⟨c a, ?_,?_⟩
  · simpa [coins] using h a
  funext b
  by_cases hb : b=a
  · simp [coins,hb]
  · simpa [coins,hb] using h b

lemma twice_tri (M : ℕ) : 2*tri M = M*(M+1) := by
  induction M with
  | zero => simp [tri]
  | succ M ih =>
    have h : tri (M+1)=tri M+(M+1) := Finset.sum_range_succ _ _
    rw [h,Nat.mul_add,ih]
    ring

lemma mass_bdd (h : ∀ b, 0 < b → b ≤ M → c b ≤ k) : mass M c ≤ tri M*k := by
  unfold mass tri
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro b hb
  by_cases hp : 0<b
  · exact Nat.mul_le_mul_left _ (h b hp (Nat.le_of_lt_succ (Finset.mem_range.mp hb)))
  · simp [Nat.eq_zero_of_not_pos hp]

lemma count_for_reserve (h : tri M*(M-2) < mass M c) :
    ∃ a, 0<a ∧ a≤M ∧ 0<c a ∧ M≤c a+1 := by
  by_contra hno
  apply h.not_ge
  apply mass_bdd
  intro b hb hb'
  by_contra hd
  exact hno ⟨b,hb,hb',by omega,by omega⟩

/-- Removing a packet of a copies of degree b preserves a-divisibility.
At least M-1 copies of degree a suffice to cover the last gap. -/
lemma pack_reserve {slack : ℕ} (ha : 0<a) (ham : a≤M)
    (hloss : tri M*(a-1) ≤ slack+a*(a-1)) (hdiv : a∣n)
    (hres : M ≤ c a+1) (hs : n+slack ≤ mass M c) :
    ∃ t ≤ c, mass M t = n := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    obtain ⟨k,hk⟩ := hdiv
    by_cases hsmall : k≤c a
    · exact ⟨coins a k,coins_le hsmall,(mass_coins ham k).trans hk.symm⟩
    have hbig : ∃ b, 0<b ∧ b≤M ∧ b≠a ∧ a≤c b := by
      by_contra hn
      let t := c - coins a (c a)
      have ht : t + coins a (c a) = c := funext fun i => Nat.sub_add_cancel (coins_le le_rfl i)
      have hm' : mass M (t+coins a (a-1)) ≤ tri M*(a-1) := by
        apply mass_bdd
        intro b hb hbm
        by_cases he : b=a
        · simp [t,coins,he]
        · have hlt : c b < a := Nat.lt_of_not_ge fun h => hn ⟨b,hb,hbm,he,h⟩
          simp [t,coins,he]
          omega
      rw [mass_add,mass_coins ham] at hm'
      have hlt := Nat.mul_lt_mul_of_pos_left (show c a < k by omega) ha
      rw [← ht,mass_add,mass_coins ham] at hs
      omega
    obtain ⟨b,hb,hbm,hba,hbc⟩ := hbig
    have hle : coins b a ≤ c := coins_le hbc
    have hrest : c-coins b a+coins b a = c := funext fun i => Nat.sub_add_cancel (hle i)
    have hm : mass M (c-coins b a) + b*a = mass M c := by
      rw [← mass_coins hbm a,← mass_add,hrest]
    have hb' : b*a ≤ n := by
      rw [hk,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    have hpos : 0<b*a := Nat.mul_pos hb ha
    have hres' : M ≤ (c-coins b a) a + 1 := by
      simpa [coins,Ne.symm hba] using hres
    obtain ⟨t,ht,hm'⟩ := ih (n-b*a) (by omega)
      (Nat.dvd_sub ⟨k,hk⟩ (dvd_mul_left _ _)) hres' (by omega)
    refine ⟨t+coins b a, (show t+coins b a ≤ c-coins b a+coins b a from fun i => Nat.add_le_add_right (ht i) _).trans hrest.le,?_⟩
    rw [mass_add,hm',mass_coins hbm]
    omega

/-- Each subcount represents a genuine conformal subvector. -/
def Stack (B : I → J → ℕ) (x : J → ℕ) (M n : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ a, 0 < c a → a∣n) ∧ ∀ t ≤ c, Split B x (mass M t)

lemma stack_zero (B : I → J → ℕ) (x : J → ℕ) (M n : ℕ) : Stack B x M n 0 := by
  refine ⟨fun a h => by simp at h, ?_⟩
  intro t ht
  have eq : t=0 := funext fun i => Nat.eq_zero_of_le_zero (ht i)
  rw [eq,mass_zero]
  exact ⟨0,fun _ => Nat.zero_le _,fun _ => row_zero _ _⟩

lemma stack_coins (hw : Uniform B w d) (hd : d≤M) (hdiv : d∣n) (k : ℕ) :
    Stack B (scaled k w) M n (coins d k) := by
  refine ⟨?_,?_⟩
  · intro a ha
    by_cases h : a=d
    · rwa [h]
    · simp [coins,h] at ha
  intro t ht
  obtain ⟨l,hl,rfl⟩ := choice_coins ht
  rw [mass_coins hd,Nat.mul_comm]
  exact ⟨scaled l w,pointwise_mul hl w,hw.scale l⟩

lemma Stack.add (hx : Stack B x M n c) (hy : Stack B y M n c') :
    Stack B (x+y) M n (c+c') := by
  refine ⟨?_,?_⟩
  · intro a ha
    rw [Pi.add_apply] at ha
    by_cases hp : 0<c a
    · exact hx.1 a hp
    · exact hy.1 a (by omega)
  intro t ht
  obtain ⟨u,hu,v,hv,rfl⟩ := le_add_decompose ht
  obtain ⟨r,hr,hr'⟩ := hx.2 u hu
  obtain ⟨s,hs,hs'⟩ := hy.2 v hv
  rw [mass_add]
  exact ⟨r+s,fun j => Nat.add_le_add (hr j) (hs j),hr'.add hs'⟩

lemma Stack.mono (hx : Stack B x M n c) (hxy : x ≤ y) : Stack B y M n c := by
  refine ⟨hx.1,?_⟩
  intro t ht
  obtain ⟨u,hu,hu'⟩ := hx.2 t ht
  exact ⟨u,hu.trans hxy,hu'⟩

/-- A numerical condition sufficient to balance every obtainable stack. -/
lemma Stack.pack {slack : ℕ} (hc : Stack B x M n c)
    (hlarge : tri M*(M-2) < mass M c) (hs : n+slack ≤ mass M c)
    (hloss : ∀ a, 0<a → a≤M → tri M*(a-1) ≤ slack+a*(a-1)) : Split B x n := by
  obtain ⟨a,ha,ham,hc',hres⟩ := count_for_reserve hlarge
  obtain ⟨t,ht,hm⟩ := pack_reserve ha ham (hloss a ha ham) (hc.1 a hc') hres hs
  exact hm ▸ hc.2 t ht

open Classical in
noncomputable def weight (x : J → ℕ) := (used x).toFinset.card

lemma weight_lt (h : used y ⊆ used x) (hj : ∃ j ∈ used x, y j = 0) :
    weight y < weight x := by
  classical
  apply Finset.card_lt_card
  refine ⟨?_,?_⟩
  · intro j hj'
    exact Set.mem_toFinset.mpr (h (Set.mem_toFinset.mp hj'))
  · obtain ⟨j,hj,he⟩ := hj
    intro hk
    have hpos : j ∈ used y := Set.mem_toFinset.mp (hk (Set.mem_toFinset.mpr hj))
    change 0 < y j at hpos
    omega

lemma weight_le (x : J → ℕ) : weight x ≤ Fintype.card J :=
  Finset.card_le_univ _

/-- The fractional decomposition uses only integer arithmetic.
Throughout the induction x/t is the residual rational vector,
and u bounds it coordinatewise. -/
lemma round_rays [Nonempty I] (hd : ∀ w d, Ray B w d → d≤M ∧ d∣n)
    {m t : ℕ} {u : J → ℕ} (hl : weight x ≤ m) (ht : 0<t) (hx : Uniform B x e)
    (hxu : x ≤ scaled t u) : ∃ c, Stack B u M n c ∧ e ≤ t*(mass M c + m*M) := by
  induction m generalizing t u x e with
  | zero =>
    have he : e=0 := by
      apply Nat.eq_zero_of_not_pos
      intro hp
      obtain ⟨j,hj⟩ := hx.nonempty hp
      have hlt := weight_lt (x:=x) (y:=0) (by intro j h; simp [used] at h) ⟨j,hj,rfl⟩
      omega
    exact ⟨0,stack_zero _ _ _ _,by omega⟩
  | succ m ih =>
    by_cases he : e=0
    · exact ⟨0,stack_zero _ _ _ _,by omega⟩
    obtain ⟨w,d,hw,hs⟩ := ray_within hx (Nat.pos_of_ne_zero he)
    obtain ⟨hdm,hdiv⟩ := hd w d hw
    obtain ⟨A,b,hA,_,hle,j,hj,hje⟩ := side_bound (hw.2.1.nonempty hw.1) hs
    let k := b/(A*t)
    have hAt := Nat.mul_pos hA ht
    have hk : A*t*k ≤ b := Nat.mul_div_le _ _
    have hk' : b < A*t*(k+1) := Nat.lt_mul_div_succ b hAt
    let y := scaled A x - scaled b w
    have hy : Uniform B y (A*e-b*d) := (hx.scale A).sub (hw.2.1.scale b) hle
    have hyl : weight y ≤ m := by
      have hlt : weight y < weight x :=
        weight_lt ((used_sub _ _).trans (scale_used A x))
          ⟨j,hj,show scaled A x j-scaled b w j=0 by rw [hje,Nat.sub_self]⟩
      omega
    have hul (i : J) : A*x i ≤ A*t*u i := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left A (hxu i)
    have hrl (i : J) : A*t*(k*w i) ≤ b*w i := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hk
    have hku : scaled k w ≤ u := by
      intro i
      exact Nat.le_of_mul_le_mul_left ((hrl i).trans ((hle i).trans (hul i))) hAt
    have hyu : y ≤ scaled (A*t) (u-scaled k w) := by
      intro i
      change A*x i-b*w i ≤ A*t*(u i-k*w i)
      rw [Nat.mul_sub]
      have hu := hul i
      have hr := hrl i
      omega
    obtain ⟨c,hc,hcm⟩ := ih hyl hAt hy hyu
    refine ⟨c+coins d k,?_,?_⟩
    · have heq : u-scaled k w + scaled k w = u :=
        funext fun i => Nat.sub_add_cancel (hku i)
      exact heq ▸ hc.add (stack_coins hw.2.1 hdm hdiv k)
    · rw [mass_add,mass_coins hdm]
      apply Nat.le_of_mul_le_mul_left _ hA
      rw [← Nat.mul_assoc]
      have hk1 : b*d ≤ A*t*(d*k+M) := by
        calc
          _ ≤ A*t*(k+1)*d := Nat.mul_le_mul_right _ hk'.le
          _ = A*t*(d*k+d) := by ring
          _ ≤ A*t*(d*k+M) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hdm _)
      have eq : A*t*(mass M c+d*k+(m+1)*M) =
          A*t*(mass M c+m*M) + A*t*(d*k+M) := by ring
      rw [eq]
      omega

theorem balance_explicit [Nonempty I] (hn : 0<n)
    (hd : ∀ w d, Ray B w d → d≤M ∧ d∣n)
    (hsize : Fintype.card J*M + tri M*(M-1) ≤ n)
    (hx : Uniform B x (2*n)) : Split B x n := by
  obtain ⟨c,hc,hcm⟩ := round_rays hd (weight_le x) (Nat.zero_lt_one) hx
    (show x ≤ scaled 1 x from fun i => by simp [scaled])
  rw [Nat.one_mul] at hcm
  have htri := Nat.mul_le_mul_left (tri M) (show M-2≤M-1 by omega)
  apply hc.pack (slack:=tri M*(M-1)) (by omega) (by omega)
  intro a _ ham
  have hle := Nat.mul_le_mul_left (tri M) (show a-1≤M-1 by omega)
  omega

lemma bool_card_bound (I : Type) [Fintype I] [DecidableEq I] :
    Fintype.card (I → Bool) ≤ 2^Fintype.card I := by
  let f := fun p : I → Bool => Finset.univ.filter (fun i => p i = true)
  rw [← Fintype.card_finset]
  apply Fintype.card_le_of_injective f
  intro p q hp
  funext i
  have h := Finset.ext_iff.mp hp i
  simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at h
  cases h₁ : p i <;> cases h₂ : q i <;> simp_all

theorem balance_from_bound {s M : ℕ} [NeZero s] (hn : 0<n)
    (hd : ∀ d, ExactDenominator (incidence (Fin s)) d → d≤M ∧ d∣n)
    (hsize : 2^s*M + tri M*(M-1) ≤ n) : AllBalanced (Fin s) n := by
  apply allBalanced_of_incidence
  intro x hx
  apply balance_explicit hn (M:=M) (fun w d hw => hd d hw.exact_denominator) _ hx
  refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right M ?_) _) hsize
  simpa only [Fintype.card_fin] using bool_card_bound (Fin s)

end Packing

section Embedding
variable {K L : Type} [Fintype K] [Fintype L]

open Classical in
noncomputable def relabel (f : J → K) (x : J → ℕ) (k : K) :=
  ∑ j, if k=f j then x j else 0

omit [Fintype K] [Fintype L] in
lemma relabel_used {f : J → K} {k : K} (h : k ∈ used (relabel f w)) :
    ∃ j ∈ used w, f j=k := by
  classical
  by_contra hc
  have h0 : relabel f w k=0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases h' : k=f j
    · have hw := Nat.eq_zero_of_not_pos (show ¬ 0<w j from fun hj => hc ⟨j,hj,h'.symm⟩)
      simp [hw]
    · simp [h']
  exact (Nat.ne_of_gt h) h0

omit [Fintype L] in
lemma row_relabel (A : I → K → ℕ) (f : J → K) (x : J → ℕ) (i : I) :
    row A (relabel f x) i = row (fun i j => A i (f j)) x i := by
  classical
  unfold row relabel
  simp only [Finset.mul_sum, mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Fintype.sum_ite_eq' _ (fun k => A i k * x j)

omit [Fintype L] in
lemma relabel_section (f : J → K) (g : K → J) (y : K → ℕ)
    (h : ∀ k ∈ used y, f (g k)=k) : relabel f (relabel g y)=y := by
  classical
  funext k
  let A := fun (_:Unit) j => if k=f j then 1 else 0
  have hrow : relabel f (relabel g y) k = row A (relabel g y) () := by
    simp [row,A,ite_mul,relabel]
  rw [hrow,row_relabel]
  unfold row
  refine (Finset.sum_congr rfl (g:=fun i => if k=i then y i else 0) ?_).trans
    (Fintype.sum_ite_eq k y)
  intro i _
  by_cases hp : 0<y i
  · simp [A,h i hp,ite_mul]
  · simp [Nat.eq_zero_of_not_pos hp]

omit [Fintype K] [Fintype L] in
lemma relabel_scale (f : J → K) (w : J → ℕ) (k : ℕ) :
    relabel f (scaled k w) = scaled k (relabel f w) := by
  classical
  funext i
  simp [relabel,scaled,Finset.mul_sum,mul_ite]

omit [Fintype L] in
lemma Ray.relabel [Nonempty I] (hw : Ray B w d)
    (A : I → K → ℕ) (f : J → K) (hf : ∀ i j, A i (f j)=B i j) :
    Ray A (BinaryDiscrepancy.relabel f w) d := by
  classical
  have he : (fun i j => A i (f j))=B := funext fun i => funext fun j => hf i j
  refine ⟨hw.1, ?_, ?_⟩
  · intro i
    rw [row_relabel,he,hw.2.1 i]
  obtain ⟨j,hj⟩ := hw.2.1.nonempty hw.1
  let _ : Nonempty ↥(used w) := ⟨⟨j,hj⟩⟩
  let fk := fun j : ↥(used w) => f j.val
  let g := fun k => (Function.invFun fk k).val
  intro y e hy hy'
  have hfg : ∀ k ∈ used y, f (g k)=k := by
    intro k hk
    obtain ⟨j,hj,hf'⟩ := relabel_used (hy hk)
    exact Function.invFun_eq (f:=fk) ⟨⟨j,hj⟩,hf'⟩
  have hback := relabel_section f g y hfg
  have hs : used (BinaryDiscrepancy.relabel g y) ⊆ used w := by
    intro j hj
    obtain ⟨k,_,rfl⟩ := relabel_used hj
    exact (Function.invFun fk k).property
  have hu : Uniform B (BinaryDiscrepancy.relabel g y) e := by
    intro i
    exact (show row A (BinaryDiscrepancy.relabel f (BinaryDiscrepancy.relabel g y)) i =
      row B (BinaryDiscrepancy.relabel g y) i by rw [row_relabel,he]).symm.trans
        (hback.symm ▸ hy' i)
  obtain ⟨k,hk,hk'⟩ := hw.2.2 _ _ hs hu
  exact ⟨k,hk,hback.symm.trans ((congrArg (BinaryDiscrepancy.relabel f) hk').trans
    (relabel_scale _ _ _))⟩

/-- Exact denominators are unaffected by adding duplicate rows and admitting
arbitrary finite column sets or repetitions. -/
lemma admit_ray {s : ℕ} [Fintype I] [Nonempty I]
    (hs : Fintype.card I ≤ s) (hb : Binary B) (hw : Ray B w d) :
    ExactDenominator (incidence (Fin s)) d := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin s) by simpa)
  let f := Function.invFun g
  let A := fun i j => B (f i) j
  have ha : Ray A w d := by
    refine ⟨hw.1,fun i => hw.2.1 (f i),?_⟩
    intro x e h h'
    refine hw.2.2 x e h ?_
    intro i
    have hi : f (g i)=i := Function.leftInverse_invFun g.injective i
    exact hi ▸ (show row B x (f (g i)) = e from h' (g i))
  let _ : Nonempty (Fin s) := Nonempty.map g inferInstance
  let ϕ := fun j i => decide (A i j = 1)
  apply (ha.relabel (incidence (Fin s)) ϕ ?_).exact_denominator
  intro i j
  have ht : A i j ≤ 1 := hb (f i) j
  simp [incidence,ϕ]
  split <;> omega

end Embedding

section FibonacciConstruction

def tot (w : J → ℕ) := ∑ j, w j

def flipRows (B : I → J → ℕ) (i : I) (j : J) := 1 - B i j

omit [Fintype J] in
lemma binary_flipRows (B : I → J → ℕ) : Binary (flipRows B) := by
  intro i j
  exact Nat.sub_le _ _

lemma tot_scale (w : J → ℕ) (k : ℕ) : tot (scaled k w) = k * tot w := by
  simp [scaled,tot,Finset.mul_sum]

lemma complement_total (hb : Binary B) (w : J → ℕ) (i : I) :
    row B w i + row (flipRows B) w i = tot w := by
  unfold row flipRows tot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Nat.add_mul,Nat.add_sub_of_le (hb i j),Nat.one_mul]

lemma Ray.complement [Nonempty I] (hw : Ray B w d) (hb : Binary B) (hd : d<tot w) :
    Ray (flipRows B) w (tot w-d) := by
  refine ⟨Nat.sub_pos_of_lt hd,?_,?_⟩
  · intro i
    have h := complement_total hb w i
    rw [hw.2.1 i] at h
    omega
  intro x e hs hx
  have hxu : Uniform B x (tot x - e) := by
    intro i
    have h := complement_total hb x i
    rw [hx i] at h
    omega
  obtain ⟨k,hk,rfl⟩ := hw.2.2 _ _ hs hxu
  obtain ⟨i⟩ := ‹Nonempty I›
  have h := complement_total hb (scaled k w) i
  rw [hw.2.1.scale k i, hx i, tot_scale] at h
  exact ⟨k,by rw [Nat.mul_sub]; omega,rfl⟩

lemma sum_option_nat (f : Option J → ℕ) :
    (∑ j, f j) = f none + ∑ j, f (some j) := by
  classical
  have h : (Finset.univ : Finset (Option J)) = insert none (Finset.univ.image some) := by
    ext a
    cases a <;> simp
  rw [h, Finset.sum_insert (by simp), Finset.sum_image (Option.some_injective J).injOn]

def extend (w : J → ℕ) (a : ℕ) : Option J → ℕ
  | none => a
  | some j => w j

def adjoin (B : I → J → ℕ) (p : J → ℕ) : Option I → Option J → ℕ
  | none => extend p 1
  | some i => extend (B i) 0

omit [Fintype J] in
lemma binary_adjoin (hb : Binary B) {p : J → ℕ} (hp : ∀ j,p j≤1) :
    Binary (adjoin B p) := by
  intro i j
  cases i <;> cases j <;> simp [adjoin,extend,hp,hb _ _]

lemma tot_extend (w : J → ℕ) (a : ℕ) : tot (extend w a) = a+tot w :=
  sum_option_nat _

def picked (p w : J → ℕ) := ∑ j, p j * w j

lemma picked_scale (p w : J → ℕ) (k : ℕ) : picked p (scaled k w) = k*picked p w := by
  unfold picked scaled
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => Nat.mul_left_comm _ _ _)

lemma picked_extend (p w : J → ℕ) (b a : ℕ) :
    picked (extend p b) (extend w a) = b*a + picked p w := sum_option_nat _

lemma row_adjoin_old (B : I → J → ℕ) (p : J → ℕ) (x : Option J → ℕ) (i : I) :
    row (adjoin B p) x (some i) = row B (fun j => x (some j)) i := by
  unfold row
  rw [sum_option_nat]
  simp [adjoin,extend]

lemma row_adjoin_new (B : I → J → ℕ) (p : J → ℕ) (x : Option J → ℕ) :
    row (adjoin B p) x none = x none + picked p (fun j => x (some j)) := by
  unfold row
  rw [sum_option_nat]
  simp [adjoin,extend,picked]

lemma Ray.adjoin (hw : Ray B w d) {p : J → ℕ} {a : ℕ} (he : a+picked p w = d) :
    Ray (BinaryDiscrepancy.adjoin B p) (extend w a) d := by
  refine ⟨hw.1,?_,?_⟩
  · intro i
    cases i with
    | none => rw [row_adjoin_new]; exact he
    | some i => rw [row_adjoin_old]; exact hw.2.1 i
  intro x e hs hx
  have hu : Uniform B (fun j => x (some j)) e :=
    fun i => (row_adjoin_old B p x i).symm.trans (hx (some i))
  have hsub : used (fun j => x (some j)) ⊆ used w := fun j hj => hs (a:=some j) hj
  obtain ⟨k,hk,heq⟩ := hw.2.2 _ _ hsub hu
  refine ⟨k,hk,?_⟩
  funext i
  cases i with
  | some j => exact congrFun heq j
  | none =>
    have h := hx none
    rw [row_adjoin_new,heq,picked_scale,hk,← he,Nat.mul_add] at h
    exact Nat.add_right_cancel h

def FullSums (w : J → ℕ) : Prop :=
  ∀ k ≤ tot w, ∃ p : J → ℕ, (∀ j, p j ≤ 1) ∧ picked p w=k

lemma FullSums.extend (hf : FullSums w) {a : ℕ} (ha : a ≤ tot w) :
    FullSums (BinaryDiscrepancy.extend w a) := by
  intro k hk
  rw [tot_extend] at hk
  by_cases h : k ≤ tot w
  · obtain ⟨p,hp,he⟩ := hf _ h
    refine ⟨BinaryDiscrepancy.extend p 0,?_,?_⟩
    · intro j
      cases j <;> simp [BinaryDiscrepancy.extend,hp]
    · rw [picked_extend,he,Nat.zero_mul,Nat.zero_add]
  obtain ⟨p,hp,he⟩ := hf (k-a) (by omega)
  refine ⟨BinaryDiscrepancy.extend p 1,?_,?_⟩
  · intro j
    cases j <;> simp [BinaryDiscrepancy.extend,hp]
  · rw [picked_extend,he,Nat.one_mul]
    omega

/-- A support-rigid binary square system with degree d, total M and
no holes in the subset sums of its multiplicities. -/
def Frame (s d M : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J), Fintype.card J = s ∧
    ∃ (B : J → J → ℕ) (w : J → ℕ), Binary B ∧ Ray B w d ∧ tot w=M ∧ FullSums w

lemma initial_frame : Frame 1 1 1 := by
  refine ⟨Unit,inferInstance,inferInstance,Fintype.card_unit,fun _ _ => 1,
    fun _ => 1,fun _ _ => le_rfl,⟨by omega,?_,?_⟩,?_,?_⟩
  · intro i
    simp [row]
  · intro x e _ hx
    have h : x () = e := by simpa [row] using hx ()
    refine ⟨e,by simp,?_⟩
    funext j
    cases j
    simp [h,scaled]
  · simp [tot]
  · intro k hk
    simp [tot] at hk
    exact ⟨fun _ => k,fun _ => hk,by simp [picked]⟩

variable {s m h : ℕ}

lemma Frame.denominator (hf : Frame m d n) (hm : m≤s) :
    ExactDenominator (incidence (Fin s)) d := by
  obtain ⟨J,inst,ne,h,B,w,hb,hw,_⟩ := hf
  exact admit_ray (h.le.trans hm) hb hw

lemma Frame.next (hf : Frame m d n) (_hd : 0<d) (hdn : d≤n)
    (hh : 0<h) (hb : h≤n) (hs : n≤d+h) : Frame (m+1) h (d+h) := by
  obtain ⟨J,inst,ne,hm,B,w,hb',hw,ht,hfull⟩ := hf
  obtain ⟨p,hp,hp'⟩ := hfull (n-h) (by omega)
  let a := d-(n-h)
  have he : a+picked p w=d := by rw [hp']; unfold a; omega
  have htot : tot (extend w a)=d+h := by rw [tot_extend,ht]; unfold a; omega
  have hnew := (hw.adjoin he).complement (binary_adjoin hb' hp)
    (show d<tot (extend w a) by omega)
  rw [show tot (extend w a)-d=h by omega] at hnew
  refine ⟨Option J,inferInstance,inferInstance,by rw [Fintype.card_option,hm],
    _,_,binary_flipRows _,hnew,htot,hfull.extend ?_⟩
  unfold a
  omega

/-- The Fibonacci sequence, with F₀ = 0 and F₁ = 1. -/
def stair : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m+2 => stair m + stair (m+1)

lemma stair_step (m : ℕ) : stair (m+2)=stair m+stair (m+1) := by rw [stair]

lemma stair_mono (m : ℕ) : stair m ≤ stair (m+1) := by
  cases m with
  | zero => decide
  | succ m => rw [stair_step m]; omega

lemma stair_pos (m : ℕ) : 0 < stair (m+1) := by
  induction m with
  | zero => decide
  | succ m ih => exact ih.trans_le (stair_mono (m+1))

lemma fibonacci_frame (m : ℕ) : Frame (m+1) (stair (m+1)) (stair (m+2)) := by
  induction m with
  | zero => exact initial_frame
  | succ m ih =>
    rw [stair_step (m+1)]
    exact ih.next (stair_pos _) (stair_mono _) (stair_pos _) le_rfl (Nat.le_add_left _ _)

/-- Every positive h up to the s-th Fibonacci number occurs in s rows. -/
theorem fibonacci_denominator (hh : 0<h) (hs : h≤stair s) :
    ExactDenominator (incidence (Fin s)) h := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    match s with
    | 0 => simp [stair] at hs; omega
    | 1 =>
      change h≤1 at hs
      have : h=1 := by omega
      subst h
      exact initial_frame.denominator le_rfl
    | m+2 =>
      by_cases h' : h≤stair (m+1)
      · obtain ⟨w,hw⟩ := (ih (m+1) (by omega) h').exists_ray
        exact admit_ray (by rw [Fintype.card_fin]; omega) (binary_incidence _) hw
      have hc : stair (m+2) ≤ stair (m+1)+h := by
        rw [stair_step]
        have := stair_mono m
        omega
      exact ((fibonacci_frame m).next (stair_pos _) (stair_mono _) hh hs hc).denominator le_rfl

end FibonacciConstruction

/-! Integrality at small orders controls the available total degree. -/

def Ladder (s n : ℕ) : Prop := ∀ d, ExactDenominator (incidence (Fin s)) d → d ∣ n

variable {s m h : ℕ}

lemma Ladder.mono (h : Ladder s n) (hm : m ≤ s) : Ladder m n := by
  intro d hd
  obtain ⟨w,hw⟩ := hd.exists_ray
  by_cases hp : m = 0
  · subst m
    have ht : Uniform (incidence (Fin 0)) 0 1 := fun i => Fin.elim0 i
    exact (hw.dvd ht (by intro j hj; simp [used] at hj)).trans (one_dvd _)
  let _ : NeZero m := ⟨hp⟩
  exact h _ (admit_ray (by simpa) (binary_incidence _) hw)

/-- The common multiple of 1,…,m+1 is divisible by (m+1) times each
entry of row m of Pascal's triangle. Direct finite-difference proof. -/
lemma common_choose (h : ∀ a, 0<a → a≤m+1 → a∣n) {k : ℕ} (hk : k≤m) :
    (m+1)*m.choose k ∣ n := by
  induction k generalizing m with
  | zero => simpa using h (m+1) (by omega) le_rfl
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨x,hx⟩ := ih (m:=m) (fun a ha h' => h a ha (by omega)) (by omega)
      obtain ⟨y,hy⟩ := ih (m:=m+1) h (by omega)
      refine ⟨x-y,?_⟩
      apply Nat.mul_right_cancel (show 0<k+1 by omega)
      rw [Nat.mul_sub,Nat.sub_mul]
      have hl : (m+1+1)*(m+1).choose (k+1)*x*(k+1) = n*(m+1+1) := by
        calc
          _ = (m+1).choose (k+1)*(k+1)*x*(m+1+1) := by ring
          _ = _ := by rw [← Nat.add_one_mul_choose_eq,← hx]
      have hr : (m+1+1)*(m+1).choose (k+1)*y*(k+1) = n*(m+1-k) := by
        calc
          _ = (m+1+1)*((m+1).choose (k+1)*(k+1))*y := by ring
          _ = _ := by rw [Nat.choose_succ_right_eq,hy]; ring
      rw [hl,hr,← Nat.mul_sub,show m+1+1-(m+1-k)=k+1 by omega]

lemma sum_choose_pow (m : ℕ) :
    ∑ k ∈ Finset.range (m+1), m.choose k = 2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : ∑ k ∈ Finset.range (m+1), m.choose (k+1) + 1 = 2^m := by
      have hx := Finset.sum_range_succ' (fun k => m.choose k) (m+1)
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : m<m+1),Nat.add_zero,
        ih,Nat.choose_zero_right] at hx
      exact hx.symm
    rw [Finset.sum_range_succ',Nat.choose_zero_right]
    simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one, Finset.sum_add_distrib, ih]
    rw [Nat.pow_succ]
    omega

lemma common_lower (hn : 0<n) (h : ∀ a, 0<a → a≤m+1 → a∣n) :
    2^m ≤ n := by
  have hl : ∑ k ∈ Finset.range (m+1), (m+1)*m.choose k ≤
      ∑ _k ∈ Finset.range (m+1), n := by
    apply Finset.sum_le_sum
    intro k hk
    exact Nat.le_of_dvd hn (common_choose h (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  rw [← Finset.mul_sum,sum_choose_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] at hl
  exact Nat.le_of_mul_le_mul_left hl (by omega)

lemma Ladder.growth (h : Ladder s n) (hn : 0<n) :
    2^stair s ≤ 2*n := by
  cases hm : stair s with
  | zero => simp; omega
  | succ m =>
    rw [Nat.pow_succ,Nat.mul_comm 2 n]
    exact Nat.mul_le_mul_right _ (common_lower hn
      (fun a ha h' => h a (fibonacci_denominator ha (hm.symm ▸ h'))))

/-! The numerical comparisons used in the two large-order arguments.
The determinant estimate itself will enter in the squared integral form
M² 4ˢ ≤ (s+1)^(s+1), so no logarithms or real arithmetic are needed. -/
section Bounds

def MeetsHadamard (s M : ℕ) := M^2 * 4^s ≤ (s+1)^(s+1)

lemma stair_aux (k : ℕ) : k+9 ≤ stair (k+7) ∧ k+9 ≤ stair (k+8) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+7=k+8 by omega,show k+1+8=k+7+2 by omega,stair_step (k+7),show k+7+1=k+8 by omega]
    have h := stair_step (k+6)
    have h' : 0 < stair (k+6) := stair_pos (k+5)
    change stair (k+8) = stair (k+6) + stair (k+7) at h
    omega

lemma stair_large (k : ℕ) :
    (k+9+1)^2 ≤ 3*stair (k+8) + 6*(k+9) ∧
    (k+9+1)^2+4 ≤ 2*stair (k+9) + 6*(k+9) ∧
    3*(k+9)+2 ≤ stair (k+9) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := stair_aux k
    have h1 : stair (k+9)=stair (k+7) + stair (k+8) := stair_step (k+7)
    have h2 : stair (k+10)=stair (k+8) + stair (k+9) := stair_step (k+8)
    rw [show k+1+8=k+9 by omega,show k+1+9=k+10 by omega]
    have he : (k+10+1)^2 = (k+9+1)^2 + 2*k + 21 := by ring
    omega

lemma cube_small (k : ℕ) : (k+10)^3 ≤ 2^(k+10) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he : (k+1+10)^3 + (k^3+27*k^2+237*k+669) = 2*(k+10)^3 := by ring
    rw [show k+1+10=k+10+1 by omega, Nat.pow_succ 2]
    rw [show k+1+10=k+10+1 by omega] at he
    omega

lemma sixth_power {M : ℕ} (hs : 9≤s) (hm : MeetsHadamard s M) :
    M^6*2^(6*s) ≤ 2^((s+1)^2) := by
  have hcube : (s+1)^3 ≤ 2^(s+1) := by
    rw [show s+1=(s-9)+10 by omega]
    exact cube_small _
  calc
    _ = (M^2*4^s)^3 := by
      rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,
        show (4:ℕ)=2^2 by rfl,← Nat.pow_mul,show 2*(s*3)=6*s by ring]
    _ ≤ ((s+1)^(s+1))^3 := Nat.pow_le_pow_left hm 3
    _ = ((s+1)^3)^(s+1) := by rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (s+1) 3]
    _ ≤ (2^(s+1))^(s+1) := Nat.pow_le_pow_left hcube _
    _ = _ := by rw [← Nat.pow_mul,Nat.pow_two]

lemma prev_large {M : ℕ} (hs : 9≤s) (hm : MeetsHadamard s M) :
    M^2 ≤ 2^stair (s-1) := by
  have h := (stair_large (s-9)).1
  rw [show s-9+9=s by omega, show s-9+8=s-1 by omega] at h
  apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ)≠0)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(6*s) from Nat.pow_pos (by omega))
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,Nat.mul_comm (stair _) 3]
  exact (sixth_power hs hm).trans (Nat.pow_le_pow_right (by omega) h)

lemma now_large {M : ℕ} (hs : 9≤s) (hm : MeetsHadamard s M) :
    4*M^3 ≤ 2^stair s := by
  have h := (stair_large (s-9)).2.1
  rw [show s-9+9=s by omega] at h
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(6*s) from Nat.pow_pos (by omega))
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,
    Nat.mul_comm (stair _) 2,Nat.mul_assoc]
  calc
    _ ≤ 4^2*2^((s+1)^2) := Nat.mul_le_mul_left _ (sixth_power hs hm)
    _ = 2^((s+1)^2+4) := by rw [Nat.pow_add,Nat.mul_comm]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by omega) h

def six {α : Type} (a b c d e f : α) (i : Fin 6) :=
  if i=0 then a else if i=1 then b else if i=2 then c else
  if i=3 then d else if i=4 then e else f

private def nineRows : Fin 6 → Fin 6 → ℕ :=
  six (six 0 0 0 1 1 1) (six 0 0 1 0 1 1) (six 1 1 0 0 1 1)
    (six 0 1 1 1 0 1) (six 1 0 1 1 0 1) (six 1 1 1 1 1 0)

private def nineWeights : Fin 6 → ℕ := six 1 1 2 2 3 4

private lemma sum_six (f : Fin 6 → ℕ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  have h : (Finset.univ : Finset (Fin 6)) = {0,1,2,3,4,5} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]

lemma nine_denominator : ExactDenominator (incidence (Fin 6)) 9 := by
  have hb : Binary nineRows := by unfold Binary; decide
  apply admit_ray (w:=nineWeights) (by rw [Fintype.card_fin]) hb
  refine ⟨by omega,?_,?_⟩
  · unfold Uniform row
    simp only [sum_six]
    decide
  intro x e _ hx
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have h4 := hx 4
  have h5 := hx 5
  norm_num [row,nineRows,six,sum_six] at h0 h1 h2 h3 h4 h5
  refine ⟨x 0,by omega,?_⟩
  funext i
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
    have hh : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
    exact hh i
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [scaled,nineWeights,six] <;> omega

lemma Ladder.all_small (h : Ladder s n) (hm : 0<m) (hm' : m≤stair s) : m∣n :=
  h _ (fibonacci_denominator hm hm')

lemma Ladder.six (h : Ladder 6 n) : 2520 ∣ n :=
  Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (h.all_small (m:=5) (by decide) (by decide))
    (h.all_small (m:=7) (by decide) (by decide))) (h.all_small (m:=8) (by decide) (by decide)))
    (h _ nine_denominator)

lemma Ladder.seven (h : Ladder 7 n) : 27720 ∣ n :=
  Nat.lcm_dvd (h.mono (by decide : 6≤7)).six (h.all_small (m:=11) (by decide) (by decide))

lemma Ladder.five (h : Ladder 5 n) : 60 ∣ n :=
  Nat.lcm_dvd (Nat.lcm_dvd (h.all_small (m:=3) (by decide) (by decide))
    (h.all_small (m:=4) (by decide) (by decide))) (h.all_small (m:=5) (by decide) (by decide))

lemma Ladder.four (h : Ladder 4 n) : 6 ∣ n :=
  Nat.lcm_dvd (h.all_small (m:=2) (by decide) (by decide))
    (h.all_small (m:=3) (by decide) (by decide))

lemma Ladder.three (h : Ladder 3 n) : 2 ∣ n :=
  h.all_small (m:=2) (by decide) (by decide)

variable {M : ℕ}

lemma MeetsHadamard.bound (h : MeetsHadamard s M) {k : ℕ}
    (hk : (s+1)^(s+1) < (k+1)^2*4^s) : M≤k := by
  by_contra hn
  exact hk.not_ge ((Nat.mul_le_mul_right (4^s)
    (Nat.pow_le_pow_left (by omega : k+1≤M) 2)).trans h)

lemma tri_mono (h : m≤M) : tri m ≤ tri M := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<2)
  rw [twice_tri,twice_tri]
  exact Nat.mul_le_mul h (by omega)

lemma sum_bound_mono (h : m≤M) :
    2^s*m + tri m*(m-1) ≤ 2^s*M + tri M*(M-1) :=
  Nat.add_le_add (Nat.mul_le_mul_left _ h)
    (Nat.mul_le_mul (tri_mono h) (Nat.sub_le_sub_right h _))

lemma tri_sq (M : ℕ) : tri M ≤ M^2 := by
  have h := twice_tri M
  rw [Nat.mul_add,Nat.mul_one] at h
  rw [Nat.pow_two]
  rcases Nat.eq_zero_or_pos M with h0|h0
  · subst M; omega
  have hm := Nat.le_mul_of_pos_left M h0
  omega

lemma size_from_ladder (hs : 6≤s) (hm : MeetsHadamard s M)
    (hn : 0<n) (hl : Ladder s n) : 2^s*M + tri M*(M-1) ≤ n := by
  rcases (show s=6 ∨ s=7 ∨ s=8 ∨ 9≤s by omega) with rfl|rfl|rfl|h
  · exact (sum_bound_mono (hm.bound (by decide : (6+1)^(6+1)<(14+1)^2*4^6))).trans
      ((show 2^6*14 + tri 14*(14-1) ≤ 2520 by decide).trans (Nat.le_of_dvd hn hl.six))
  · have hM : M≤32 := hm.bound (by decide)
    exact (sum_bound_mono hM).trans
      ((show 2^7*32 + tri 32*(32-1) ≤ 27720 by decide).trans (Nat.le_of_dvd hn hl.seven))
  · have hM : M≤76 := hm.bound (by decide)
    have hg := hl.growth hn
    change 2097152≤2*n at hg
    have ht := twice_tri 76
    norm_num at ht
    refine (sum_bound_mono hM).trans ?_
    norm_num
    omega
  have hg := hl.growth hn
  have h3 := now_large h hm
  have htri : tri M*(M-1) ≤ M^3 :=
    (Nat.mul_le_mul (tri_sq M) (Nat.sub_le M 1)).trans_eq (Nat.pow_succ M 2).symm
  by_cases hb : 2^s≤M
  · have hpos : 0<M := (Nat.pow_pos (by omega : 0<2)).trans_le hb
    have hx : 2^s*M ≤ M^3 := by
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_right M (hb.trans (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ hpos))
    omega
  have h2 : 2^s*M ≤ 2^(3*s) := by
    calc
      _ ≤ 2^s*2^s := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have ht := (stair_large (s-9)).2.2
  rw [show s-9+9=s by omega] at ht
  have hpow := Nat.pow_le_pow_right (by omega : 0<2) ht
  rw [Nat.pow_add] at hpow
  norm_num at hpow
  omega

/-- If d divides the whole size, it must divide half the size. -/
lemma forced_divisor (h : AllBalanced (Fin s) n)
    (hd : ExactDenominator (incidence (Fin s)) d) (hle : d ∣ 2*n) : d∣n := by
  obtain ⟨w,hw⟩ := hd.exists_ray
  obtain ⟨k,hk⟩ := hle
  rw [Nat.mul_comm d k] at hk
  have hx : Uniform (incidence (Fin s)) (scaled k w) (2*n) :=
    hk.symm ▸ hw.2.1.scale k
  obtain ⟨y,hy,hu⟩ := incidence_of_allBalanced h _ hx
  exact hw.dvd hu ((used_le hy).trans (scale_used _ _))

lemma size_from_previous (hs : 1≤s) (hm : MeetsHadamard s M) (hn : 0<n)
    (hl : Ladder (s-1) n) (hbal : AllBalanced (Fin s) n) : (M-2)*M≤2*n := by
  rcases (show s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ 9≤s by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · have hM : M≤1 := hm.bound (by decide)
    rw [show M-2=0 by omega]; omega
  · have hM : M≤1 := hm.bound (by decide)
    rw [show M-2=0 by omega]; omega
  · have hM : M≤2 := hm.bound (by decide)
    rw [show M-2=0 by omega]; omega
  · have hM : M≤3 := hm.bound (by decide)
    have hn' := Nat.le_of_dvd hn (Ladder.three hl)
    exact (Nat.mul_le_mul (Nat.sub_le_sub_right hM 2) hM).trans (by omega)
  · have hM : M≤6 := hm.bound (by decide)
    have hn' := Ladder.four hl
    have h4 : 4∣n := forced_divisor hbal (fibonacci_denominator (by decide) (by decide)) (by omega)
    exact (Nat.mul_le_mul (Nat.sub_le_sub_right hM 2) hM).trans (by omega)
  · have hM : M≤14 := hm.bound (by decide)
    have hn' := Ladder.five hl
    have h8 : 8∣n := forced_divisor hbal (fibonacci_denominator (by decide) (by decide)) (by omega)
    exact (Nat.mul_le_mul (Nat.sub_le_sub_right hM 2) hM).trans (by omega)
  · have hM : M≤32 := hm.bound (by decide)
    have hn' := Nat.le_of_dvd hn (Ladder.six hl)
    exact (Nat.mul_le_mul (Nat.sub_le_sub_right hM 2) hM).trans (by omega)
  · have hM : M≤76 := hm.bound (by decide)
    have hg := hl.growth hn
    change 8192≤2*n at hg
    exact (Nat.mul_le_mul (Nat.sub_le_sub_right hM 2) hM).trans (by omega)
  have hM := prev_large h hm
  rw [Nat.pow_two] at hM
  exact (Nat.mul_le_mul_right M (Nat.sub_le _ _)).trans (hM.trans (hl.growth hn))

end Bounds

section ExactCorrection

/-- Compress a signed profile supported on the old columns back to the
matrix B. Only its image in the integer lattice is relevant. -/
lemma signed_pull {K : Type} [Fintype K] [Nonempty J]
    {A : I → K → ℕ} (f : J → K) (hf : ∀ i j, A i (f j) = B i j)
    {v : K → ℤ} (hv : Encodes (relabel f w) v) :
    ∃ z : J → ℤ, ∀ i, irow A v i = irow B z i := by
  classical
  let g := Function.invFun f
  let z := fun j => ∑ k, if j=g k then v k else 0
  refine ⟨z,?_⟩
  intro i
  unfold irow z
  simp only [Finset.mul_sum, mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_ite_eq' (g k) (fun j => (B i j:ℤ)*v k)]
  by_cases he : relabel f w k=0
  · simp [hv k he]
  obtain ⟨j,_,hj⟩ := relabel_used (show k∈used (relabel f w) from Nat.pos_of_ne_zero he)
  have hg : f (g k)=k := Function.invFun_eq ⟨j,hj⟩
  rw [← hf,hg]

variable {K : Type} [Fintype K] {A : I → K → ℕ}

/-- The exceptional columns sum to the double target modulo B, but
no subprofile sums to the single target. -/
def Trap (A : I → K → ℕ) (B : I → J → ℕ) (x : K → ℕ) (n : ℕ) : Prop :=
  (∃ q : J → ℤ, ∀ i, (row A x i:ℤ) + irow B q i = (2*n:ℤ)) ∧
    ∀ y ≤ x, ∀ z : J → ℤ, ¬ ∀ i, (row A y i:ℤ) + irow B z i = (n:ℤ)

lemma exists_trap [Fintype I] [Nonempty I] [Nonempty J]
    (hw : Ray B w d) (hp : ∀ j, 0 < w j) (hd : ¬ d∣n)
    (hb : Binary A) (hc : Complete A)
    (f : J → K) (hf : ∀ i j, A i (f j)=B i j) :
    ∃ x, Trap A B x n := by
  obtain ⟨q,hq,hbox⟩ := empty_box hw hd
  have hw' := hw.relabel A f hf
  obtain ⟨x,u,hu,he,hpart⟩ := realizes_all hw' hb hc (err B (2*n) q)
  obtain ⟨r,hr⟩ := signed_pull f hf hu
  refine ⟨x,⟨q-r,?_⟩,?_⟩
  · intro i
    rw [irow_sub,he i,hr i]
    unfold err
    rw [Nat.cast_mul,Nat.cast_ofNat]
    omega
  intro y hy z hz
  obtain ⟨v,hv,hv'⟩ := hpart y hy
  obtain ⟨t,ht⟩ := signed_pull f hf hv
  apply hbox (z+t) (fun j hj => False.elim ((hp j).ne' hj))
  intro i
  have h := hv' i
  dsimp only at h
  rw [ht i] at h
  have hi : err B n (z+t) i = (row A y i:ℤ) - irow B t i := by
    unfold err
    rw [irow_add]
    have := hz i
    omega
  rwa [hi]

lemma tot_add (x y : J → ℕ) : tot (x+y)=tot x+tot y := by
  simp [tot,Finset.sum_add_distrib]

lemma tot_sub (hy : y≤x) : tot (x-y)+tot y=tot x := by
  rw [← tot_add, show x-y+y=x from funext fun j => Nat.sub_add_cancel (hy j)]

lemma tot_of_eq (hx : tot x = 0) : x=0 := by
  funext j
  exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum
    (f:=x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hx.le)

/-- A chain of subprofiles differing by one column at a time. -/
lemma profile_chain (x : J → ℕ) :
    ∃ f : ℕ → J → ℕ, (∀ k≤tot x, f k ≤ x ∧ tot (f k)=k) ∧
      ∀ a b, a≤b → b≤tot x → f a≤f b := by
  classical
  suffices ∀ m, ∀ x : J → ℕ, tot x=m →
      ∃ f : ℕ → J → ℕ, (∀ k≤m, f k ≤ x ∧ tot (f k)=k) ∧
        ∀ a b, a≤b → b≤m → f a≤f b from this _ x rfl
  intro m
  induction m with
  | zero =>
    intro x hx
    exact ⟨fun _ => x,fun k hk => ⟨le_rfl,by change tot x=k; omega⟩,fun _ _ _ _ => le_rfl⟩
  | succ m ih =>
    intro x hx
    have hne : ∃ j, 0<x j := by
      by_contra h
      have h0 : x=0 := funext fun j => Nat.eq_zero_of_not_pos fun hj => h ⟨j,hj⟩
      simp [h0,tot] at hx
    obtain ⟨j,hj⟩ := hne
    have hj' : copies j 1 ≤ x := by
      intro i
      by_cases hi : i=j
      · simpa [copies,hi] using (show 1≤x j from hj)
      · simp [copies,hi]
    have ht := tot_sub hj'
    have hc : tot (copies j 1)=1 := by simp [copies,tot]
    have hle : x-copies j 1 ≤ x := fun _ => Nat.sub_le _ _
    obtain ⟨f,hf,hf'⟩ := ih (x-copies j 1) (by omega)
    refine ⟨fun k => if k≤m then f k else x,?_,?_⟩
    · intro k hk
      by_cases h : k≤m
      · simp only [ite_eq_left h]
        exact ⟨(hf k h).1.trans hle,(hf k h).2⟩
      · simp only [ite_eq_right h]
        exact ⟨le_rfl,by omega⟩
    intro a b hab _
    dsimp only
    by_cases h : b≤m
    · rw [ite_eq_left h,ite_eq_left (hab.trans h)]
      exact hf' _ _ hab h
    rw [ite_eq_right h]
    split
    · exact (hf _ ‹_›).1.trans hle
    · exact le_rfl

variable {x₀ : K → ℕ}

lemma Trap.remove (h : Trap A B x₀ n) {y : K → ℕ} (hy : y ≤ x₀)
    {v : J → ℤ} (hv : ∀ i, (row A y i:ℤ) = irow B v i) : Trap A B (x₀-y) n := by
  obtain ⟨q,hq⟩ := h.1
  refine ⟨⟨q+v,?_⟩, fun z hz => h.2 z (hz.trans (fun _ => Nat.sub_le _ _))⟩
  intro i
  have hr := row_add A (x₀-y) y i
  rw [show x₀-y+y=x₀ from funext fun j => Nat.sub_add_cancel (hy j)] at hr
  have hi := hq i
  rw [irow_add,← hv i]
  omega

/-- A finite quotient in which equal classes have difference in the
integral image of B. -/
def IndexBound (B : I → J → ℕ) (r : ℕ) : Prop :=
  ∃ (G : Type) (_ : Fintype G), Fintype.card G ≤ r ∧
    ∃ F : (I → ℤ) → G, ∀ a b, F a=F b → ∃ q, ∀ i, a i - b i = irow B q i

lemma short_trap {r : ℕ} (he : ∃ x, Trap A B x n) (hr : IndexBound B r) :
    ∃ x, Trap A B x n ∧ tot x + 2 ≤ r := by
  classical
  let P := fun k => ∃ x, Trap A B x n ∧ tot x=k
  have h : ∃ k, P k := by obtain ⟨x,hx⟩ := he; exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,hmin⟩ := Nat.find_spec h
  obtain ⟨G,inst,hg,F,hF⟩ := hr
  obtain ⟨f,hf,hf'⟩ := profile_chain x
  let tag := fun k => F (fun i => (row A (f k) i : ℤ))
  let t := F (fun _ => (n:ℤ))
  have hnot : ∀ a ≤ tot x, t ≠ tag a := by
    intro a ha heq
    obtain ⟨q,hq⟩ := hF _ _ heq
    apply hx.2 (f a) (hf a ha).1 q
    intro i
    have hi : (n:ℤ)-row A (f a) i = irow B q i := hq i
    omega
  have hinj : ∀ a b, a≤b → b≤tot x → tag a=tag b → a=b := by
    intro a b hab hb heq
    obtain ⟨q,hq⟩ := hF _ _ heq.symm
    have hfba := hf' a b hab hb
    have hby : f b - f a ≤ x :=
      (show f b-f a ≤ f b from fun _ => Nat.sub_le _ _).trans (hf b hb).1
    have hv : ∀ i, (row A (f b - f a) i:ℤ) = irow B q i := by
      intro i
      have hi : (row A (f b) i:ℤ)-row A (f a) i = irow B q i := hq i
      have he := row_add A (f b-f a) (f a) i
      rw [show f b - f a + f a = f b from funext fun j => Nat.sub_add_cancel (hfba j)] at he
      omega
    have hm := Nat.find_min' h (show P (tot (x-(f b-f a))) from ⟨_,hx.remove hby hv,rfl⟩)
    have h1 := tot_sub hby
    have h2 := tot_sub hfba
    rw [(hf a (hab.trans hb)).2,(hf b hb).2] at h2
    omega
  let g : Option (Fin (tot x+1)) → G := fun u => match u with
    | none => t
    | some a => tag a
  have hgi : Function.Injective g := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact False.elim (hnot j.val (Nat.le_of_lt_succ j.isLt) h)
    | some i =>
      cases j with
      | none => exact False.elim (hnot i.val (Nat.le_of_lt_succ i.isLt) h.symm)
      | some j =>
        apply congrArg some
        apply Fin.ext
        rcases le_total i.val j.val with hle | hle
        · exact hinj _ _ hle (Nat.le_of_lt_succ j.isLt) h
        · exact (hinj _ _ hle (Nat.le_of_lt_succ i.isLt) h.symm).symm
  have hg' := (Fintype.card_le_of_injective g hgi).trans hg
  rw [Fintype.card_option,Fintype.card_fin] at hg'
  exact ⟨x,hx,hg'⟩

variable [Fintype I]

/-- Integer row functionals isolating each old column and uniformly
bounded above on binary inputs. For a square minor they are the
appropriately signed rows of the adjugate. -/
def Controls (B : I → J → ℕ) (M : ℕ) : Prop :=
  ∀ j, ∃ (c : I → ℤ) (k : ℤ), 0 < k ∧
    (∀ q : J → ℤ, (∑ i, c i * irow B q i) = k * q j) ∧
    ∀ b : I → ℕ, (∀ i, b i≤1) → (∑ i, c i * (b i:ℤ)) ≤ (M:ℤ)

lemma controls_sum {M : ℕ} (hb : Binary A) (c : I → ℤ)
    (hc : ∀ b : I → ℕ, (∀ i, b i≤1) → (∑ i, c i * (b i:ℤ)) ≤ (M:ℤ)) (x : K → ℕ) :
    (∑ i, c i * (row A x i:ℤ)) ≤ (M:ℤ) * tot x := by
  unfold row tot
  simp only [Nat.cast_sum,Nat.cast_mul, Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hc (fun i => A i j) (fun i => hb i j)) (Nat.cast_nonneg _)

lemma Controls.bulk {M : ℕ} (hc : Controls B M) (hw : Uniform B w d) (hd : 0<d)
    (hp : ∀ j, 0 < w j) (hb : Binary A) (hx : Trap A B x₀ n)
    (hm : M*tot x₀ ≤ 2*n) : ∃ y, ∀ i, row A x₀ i + row B y i = 2*n := by
  obtain ⟨q,hq⟩ := hx.1
  have hqp (j : J) : 0 ≤ q j := by
    obtain ⟨c,k,hk,hc,hc'⟩ := hc j
    have h0 := hc (liftN w)
    simp only [irow_lift, hw _,← Finset.sum_mul,liftN] at h0
    have hpos : 0 < k*(w j:ℤ) := mul_pos hk (Nat.cast_pos.mpr (hp j))
    have hsum : 1 ≤ ∑ i, c i := by
      by_contra hn
      have hz := mul_nonpos_of_nonpos_of_nonneg
        (show (∑ i, c i) ≤ 0 by omega) (show (0:ℤ)≤d by omega)
      omega
    have htotal : (∑ i, c i*(row A x₀ i:ℤ)) + k*q j = (∑ i, c i)*(2*n:ℤ) := by
      rw [← hc q,← Finset.sum_add_distrib,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_add,hq i]
    have hu := controls_sum hb c hc' x₀
    have hm' : (M:ℤ)*tot x₀ ≤ (2*n:ℤ) := by exact_mod_cast hm
    have hn' := le_mul_of_one_le_left (by omega : 0 ≤ (2*n:ℤ)) hsum
    by_contra hneg
    have := mul_neg_of_pos_of_neg hk (show q j < 0 by omega)
    omega
  let y := fun j => (q j).toNat
  have hy : liftN y=q := funext fun j => Int.toNat_of_nonneg (hqp j)
  refine ⟨y,?_⟩
  intro i
  have h := hq i
  rw [← hy,irow_lift] at h
  omega

lemma AllBalanced.restrict {I K : Type} [Nonempty I] (h : AllBalanced K n)
    (f : I ↪ K) : AllBalanced I n := by
  intro V _ U E hu he
  let g := Function.invFun f
  obtain ⟨r,hr,hc⟩ := h V U (fun k => E (g k)) (fun k => hu (g k)) (fun k => he (g k))
  refine ⟨r,hr,?_⟩
  intro i
  have hi : g (f i)=i := Function.leftInverse_invFun f.injective i
  simpa only [hi] using hc (f i)

/-- Short-exceptional-list obstruction, with bound (M−2)M. -/
theorem obstruction_bound [Nonempty I] [Nonempty J] {M : ℕ}
    (hb : Binary B) (hw : Ray B w d) (hp : ∀ j, 0 < w j) (hd : ¬ d∣n)
    (hh : IndexBound B M) (hc : Controls B M)
    (hs : (M-2)*M≤2*n) : ¬AllBalanced I n := by
  classical
  let A := incidence I
  let f := fun j i => decide (B i j=1)
  have hf (i j) : A i (f j)=B i j := by
    have h := hb i j
    simp [A,incidence,f]
    split <;> omega
  obtain ⟨x,hx,hx'⟩ := short_trap (exists_trap hw hp hd
      (binary_incidence I) (complete_incidence I) f hf) hh
  obtain ⟨y,hy⟩ := hc.bulk hw.2.1 hw.1 hp (binary_incidence I) hx
    (by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_right _ (by omega : tot x≤M-2)).trans hs)
  have he : (fun i j => A i (f j))=B := funext fun i => funext fun j => hf i j
  have hu : Uniform A (x+relabel f y) (2*n) := by
    intro i
    rw [row_add,row_relabel,he]
    exact hy i
  intro h
  obtain ⟨z,hz,hzu⟩ := incidence_of_allBalanced h _ hu
  obtain ⟨p,hp',r,hr,rfl⟩ := le_add_decompose hz
  obtain ⟨v,hv⟩ := signed_pull f hf (enc_of_used (used_le hr))
  apply hx.2 p hp' v
  intro i
  rw [← hv i,irow_lift]
  have h' := hzu i
  rw [row_add] at h'
  rw [← Nat.cast_add]
  exact congrArg (Nat.cast : ℕ → ℤ) h'

end ExactCorrection

/-- The integral binary determinant ceiling. -/
def hcap (s : ℕ) := Nat.sqrt ((s+1)^(s+1) / 4^s)

lemma hcap_spec {s M : ℕ} : M≤hcap s ↔ MeetsHadamard s M := by
  unfold hcap MeetsHadamard
  rw [Nat.le_sqrt,Nat.le_div_iff_mul_le (Nat.pow_pos (by omega)),Nat.pow_two]

lemma hcap_meets (s : ℕ) : MeetsHadamard s (hcap s) := hcap_spec.mp le_rfl

/-- The finite-index certificate on a square, strictly positive support. -/
def MinorCertificate (s d : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J), Fintype.card J ≤ s ∧
    ∃ (B : J → J → ℕ) (w : J → ℕ), Binary B ∧ Ray B w d ∧
      (∀ j, 0 < w j) ∧ IndexBound B (hcap s) ∧ Controls B (hcap s)

lemma MinorCertificate.le (h : MinorCertificate s d) : d≤hcap s := by
  obtain ⟨J,inst,hj,_,B,w,_,hw,hp,⟨G,inst',hg,F,hF⟩,_⟩ := h
  let f := fun k : Fin d => F (fun _ => (k.val:ℤ))
  have hinj (a b : Fin d) (hle : b.val≤a.val) (he : f a=f b) : a=b := by
    obtain ⟨q,hq⟩ := hF _ _ he
    have hdiv : d∣a.val-b.val := hw.signed_dvd
      (q:=q) (fun j hj => False.elim ((hp j).ne' hj))
      (fun i => by rw [Nat.cast_sub hle]; exact (hq i).symm)
    apply Fin.ext
    by_contra hne
    have hlt := Nat.le_of_dvd (show 0<a.val-b.val by omega) hdiv
    omega
  have hf : Function.Injective f := by
    intro a b he
    rcases le_total b.val a.val with h'|h'
    · exact hinj a b h' he
    · exact (hinj b a h' he.symm).symm
  simpa only [Fintype.card_fin] using (Fintype.card_le_of_injective f hf).trans hg

lemma MinorCertificate.force (h : MinorCertificate s d) (hn : 0<n) (hs : 0<s)
    (hl : Ladder (s-1) n) (hb : AllBalanced (Fin s) n) : d ∣ n := by
  classical
  obtain ⟨J,inst,hj,hcard,B,w,hb',hw,hp,hi,hc⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (Fin s) by simpa)
  by_contra hd
  exact obstruction_bound hb' hw hp hd hi hc
    (size_from_previous hs (hcap_meets _) hn hl hb) (hb.restrict f)

lemma ladder_zero (n : ℕ) : Ladder 0 n := by
  intro d hd
  obtain ⟨w,hw⟩ := hd.exists_ray
  have ht : Uniform (incidence (Fin 0)) 0 1 := fun i => Fin.elim0 i
  exact (hw.dvd ht (by intro j hj; simp [used] at hj)).trans (one_dvd _)

def MinorTheorem : Prop := ∀ s d, 0<s → ExactDenominator (incidence (Fin s)) d →
  MinorCertificate s d

theorem force_ladder (hc : MinorTheorem) (hn : 0<n) (hb : AllBalanced (Fin s) n) :
    Ladder s n := by
  induction s with
  | zero => exact ladder_zero _
  | succ s ih =>
    have hl : Ladder s n := by
      by_cases h : s=0
      · subst s; exact ladder_zero _
      let _ : NeZero s := ⟨h⟩
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin s) ≤ Fintype.card (Fin (s+1)) by
          rw [Fintype.card_fin,Fintype.card_fin]; omega)
      exact ih (hb.restrict f)
    intro d hd
    exact (hc _ d (by omega) hd).force hn (by omega) hl hb

theorem high_ladder (hc : MinorTheorem) (hn : 0<n) (hs : 6≤s) (hl : Ladder s n) :
    AllBalanced (Fin s) n := by
  let _ : NeZero s := ⟨by omega⟩
  exact balance_from_bound (M:=hcap s) hn
    (fun d hd => ⟨(hc s d (by omega) hd).le,hl d hd⟩)
    (size_from_ladder hs (hcap_meets _) hn hl)

section Tiny

/-- Degree bound required of a single nonempty regular subprofile.
It is enough to produce one such subprofile for each nonempty input. -/
def TinyBound (B : I → J → ℕ) (M : ℕ) : Prop :=
  ∀ x e, 0<e → Uniform B x e → ∃ d, 0<d ∧ d≤M ∧ Split B x d

lemma TinyBound.stack [Nonempty I] {M : ℕ} (ht : TinyBound B M)
    (hd : ∀ d, 0<d → d≤M → d∣n) (hx : Uniform B x e) :
    ∃ c, Stack B x M n c ∧ mass M c=e := by
  induction e using Nat.strong_induction_on generalizing x with
  | h e ih =>
    by_cases he : e=0
    · exact ⟨0,stack_zero _ _ _ _,(mass_zero M).trans he.symm⟩
    obtain ⟨d,hp,hM,y,hy,hu⟩ := ht _ _ (Nat.pos_of_ne_zero he) hx
    have hde := hu.le hx hy
    obtain ⟨c,hc,hc'⟩ := ih (e-d) (by omega) (hx.sub hu hy)
    have h := hc.add (stack_coins hu hM (hd d hp hM) 1)
    have hs : scaled 1 y=y := funext fun j => Nat.one_mul _
    have he' : x-y+y=x := funext fun j => Nat.sub_add_cancel (hy j)
    rw [hs,he'] at h
    exact ⟨_,h,by rw [mass_add,mass_coins hM,hc',Nat.mul_one]; omega⟩

def TinyTheorem : Prop := ∀ s, 0<s → s≤5 →
  TinyBound (incidence (Fin s)) (stair s)

lemma low_ladder (ht : TinyTheorem) (hn : 0<n) (hp : 0<s) (hs : s≤5) (hl : Ladder s n) :
    AllBalanced (Fin s) n := by
  let _ : NeZero s := ⟨hp.ne'⟩
  apply allBalanced_of_incidence
  intro x hx
  obtain ⟨c,hc,hm⟩ := (ht s hp hs).stack (fun _ hd h => hl.all_small hd h) hx
  have hh : tri (stair s)*(stair s-2) < 2*n ∧
      ∀ a, 0<a → a≤stair s → tri (stair s)*(a-1) ≤ n+a*(a-1) := by
    rcases (show s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 by omega) with rfl|rfl|rfl|rfl|rfl
    · change 1*(1-2)<2*n ∧ ∀ a,0<a → a≤1 → 1*(a-1)≤n+a*(a-1)
      constructor <;> intros <;> omega
    · change 1*(1-2)<2*n ∧ ∀ a,0<a → a≤1 → 1*(a-1)≤n+a*(a-1)
      constructor <;> intros <;> omega
    · have h := Nat.le_of_dvd hn hl.three
      change 3*(2-2)<2*n ∧ ∀ a,0<a → a≤2 → 3*(a-1)≤n+a*(a-1)
      refine ⟨by omega,?_⟩
      intro a hu ha
      rcases (show a=1 ∨ a=2 by omega) with rfl|rfl <;> omega
    · have h := Nat.le_of_dvd hn hl.four
      change 6*(3-2)<2*n ∧ ∀ a,0<a → a≤3 → 6*(a-1)≤n+a*(a-1)
      refine ⟨by omega,?_⟩
      intro a hu ha
      rcases (show a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl <;> omega
    · have h := Nat.le_of_dvd hn hl.five
      change 15*(5-2)<2*n ∧ ∀ a,0<a → a≤5 → 15*(a-1)≤n+a*(a-1)
      constructor <;> intros <;> omega
  exact hc.pack (slack:=n) (by omega) (by omega) hh.2

end Tiny

def ExactLaw : Prop := ∀ s n, 0<s → 0<n → (AllBalanced (Fin s) n ↔ Ladder s n)

theorem from_two_inputs (hc : MinorTheorem) (ht : TinyTheorem) : ExactLaw := by
  intro s n hs hn
  refine ⟨force_ladder hc hn,?_⟩
  intro h
  rcases (show s≤5 ∨ 6≤s by omega) with h'|h'
  · exact low_ladder ht hn hs h' h
  · exact high_ladder hc hn h' h

section ExtremalNumbers

/-- Exact minimum number of rows of a binary system having a unique
nonnegative rational solution of least denominator d. -/
lemma denominator_exists (hd : 0<d) :
    ∃ s, 0<s ∧ ExactDenominator (incidence (Fin s)) d :=
  ⟨d+7,by omega,fibonacci_denominator hd (by have := (stair_aux d).1; omega)⟩

open Classical in
noncomputable def t (d : ℕ) : ℕ :=
  if h : 0<d then Nat.find (denominator_exists h) else 0

lemma t_spec (hd : 0<d) :
    0<t d ∧ ExactDenominator (incidence (Fin (t d))) d := by
  classical
  rw [t,dite_eq_left hd]
  exact Nat.find_spec (denominator_exists hd)

lemma t_iff (hd : 0<d) (hs : 0<s) :
    t d ≤ s ↔ ExactDenominator (incidence (Fin s)) d := by
  classical
  constructor
  · intro h
    have ht := t_spec hd
    let _ : NeZero (t d) := ⟨ht.1.ne'⟩
    obtain ⟨w,hw⟩ := ht.2.exists_ray
    exact admit_ray (by simpa) (binary_incidence _) hw
  intro h
  rw [t,dite_eq_left hd]
  exact Nat.find_min' _ ⟨hs,h⟩

/-- Complete complements of singletons give an elementary finite
witness ensuring that the discrepancy number exists. -/
lemma denominator_succ (hd : 0<d) :
    ExactDenominator (incidence (Fin (d+1))) d := by
  let B := fun i j : Fin (d+1) => if i=j then 1 else 0
  let w := fun _ : Fin (d+1) => (1:ℕ)
  have hb : Binary B := by intro i j; unfold B; split <;> omega
  have row₁ (x : Fin (d+1) → ℕ) (i) : row B x i = x i := by
    simp [row,B,ite_mul]
  have hw : Ray B w 1 := by
    refine ⟨by omega,fun i => row₁ w i,?_⟩
    intro x e _ hx
    refine ⟨e,by omega,?_⟩
    funext i
    have h := (row₁ x i).symm.trans (hx i)
    simp [scaled,w,h]
  have ht : tot w=d+1 := by simp [tot,w]
  have h := hw.complement hb (by omega)
  rw [ht,show d+1-1=d by omega] at h
  exact admit_ray (by rw [Fintype.card_fin]) (binary_flipRows _) h

/-- For positive s, all N-uniform families with at most s edges admit
a perfect two-colouring precisely if N is even and the half-size condition
holds. In the odd case already a single edge cannot be split evenly. -/
def Balanced (s N : ℕ) := 2∣N ∧ AllBalanced (Fin s) (N/2)

lemma Balanced.mono {N : ℕ} (h : Balanced s N) (hm : 0<m) (hms : m≤s) : Balanced m N := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Fin s) by simpa)
  exact ⟨h.1,h.2.restrict f⟩

lemma discrepancy_exists {N : ℕ} (hn : 0<N) : ∃ s, 0<s ∧ ¬ Balanced s N := by
  refine ⟨N+1,by omega,?_⟩
  rintro ⟨he,hb⟩
  have h : N∣N/2 := forced_divisor hb (denominator_succ hn)
    (by rw [Nat.mul_div_cancel' he])
  have := Nat.le_of_dvd (show 0<N/2 by omega) h
  omega

open Classical in
/-- Minimum number of edges in an N-uniform hypergraph of positive
discrepancy, with value zero by convention at N=0. -/
noncomputable def f (N : ℕ) : ℕ :=
  if h : 0<N then Nat.find (discrepancy_exists h) else 0

variable {N : ℕ}

lemma f_spec (hn : 0<N) : 0<f N ∧ ¬Balanced (f N) N := by
  classical
  rw [f,dite_eq_left hn]
  exact Nat.find_spec (discrepancy_exists hn)

lemma f_iff (hn : 0<N) (hs : 0<s) : s<f N ↔ Balanced s N := by
  classical
  constructor
  · intro h
    rw [f,dite_eq_left hn] at h
    by_contra h'
    exact Nat.find_min _ h ⟨hs,h'⟩
  intro h
  exact Nat.lt_of_not_ge fun he => (f_spec hn).2 (h.mono (f_spec hn).1 he)

lemma ExactLaw.test (law : ExactLaw) (hs : 0<s) (hn : 0<N) :
    s < f N ↔ ∀ d, 0<d → t d≤s → 2*d∣N := by
  rw [f_iff hn hs]
  constructor
  · rintro ⟨he,hb⟩ d hd hle
    have hdiv := (law _ _ hs (by omega : 0<N/2)).mp hb d ((t_iff hd hs).mp hle)
    simpa only [Nat.mul_div_cancel' he] using Nat.mul_dvd_mul_left 2 hdiv
  intro h
  have he : 2∣N := by
    have ht : t 1≤s := (t_iff (by omega) hs).mpr
      (initial_frame.denominator hs)
    simpa using h 1 (by omega) ht
  refine ⟨he,(law _ _ hs (by omega : 0<N/2)).mpr ?_⟩
  intro d hd
  apply Nat.dvd_of_mul_dvd_mul_left (show 0<2 by omega)
  rw [Nat.mul_div_cancel' he]
  exact h d hd.1 ((t_iff hd.1 hs).mpr hd)

lemma ExactLaw.minimum (law : ExactLaw) (hn : 0<n) :
    (∃ d, 0<d ∧ ¬ d∣n ∧ t d = f (2*n)) ∧
      ∀ d, 0<d → ¬ d∣n → f (2*n) ≤ t d := by
  have h2 : 0<2*n := by omega
  have hmin : ∀ d, 0<d → ¬ d∣n → f (2*n) ≤ t d := by
    intro d hd hnd
    by_contra h
    have hd' := (law.test (t_spec hd).1 h2).mp (Nat.lt_of_not_ge h) d hd le_rfl
    exact hnd (Nat.dvd_of_mul_dvd_mul_left (by omega) hd')
  refine ⟨?_,hmin⟩
  by_contra hh
  apply (Nat.lt_irrefl (f (2*n)))
  apply (law.test (f_spec h2).1 h2).mpr
  intro d hd hle
  by_cases h : d∣n
  · exact Nat.mul_dvd_mul_left _ h
  · exact False.elim (hh ⟨d,hd,h,le_antisymm hle (hmin d hd h)⟩)

/-- Exact answer to the sum question, via the stronger gcd law. -/
theorem ExactLaw.gcd_sum (law : ExactLaw) {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    f (Nat.gcd a b) = min (f a) (f b) ∧ min (f a) (f b) ≤ f (a+b) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hgcd (s) (hs : 0<s) : s<f (Nat.gcd a b) ↔ s<min (f a) (f b) := by
    rw [lt_min_iff,law.test hs hg,law.test hs ha,law.test hs hb]
    exact ⟨fun h => ⟨fun d hd ht => (Nat.dvd_gcd_iff.mp (h d hd ht)).1,
      fun d hd ht => (Nat.dvd_gcd_iff.mp (h d hd ht)).2⟩,
      fun h d hd ht => Nat.dvd_gcd (h.1 d hd ht) (h.2 d hd ht)⟩
  have hm : 0 < min (f a) (f b) := lt_min (f_spec ha).1 (f_spec hb).1
  refine ⟨le_antisymm ?_ ?_,?_⟩
  · exact Nat.le_of_not_gt fun h => (Nat.lt_irrefl _) ((hgcd _ hm).mp h)
  · exact Nat.le_of_not_gt fun h => (Nat.lt_irrefl _) ((hgcd _ (f_spec hg).1).mpr h)
  by_contra h
  have hab : 0<a+b := by omega
  have hp := (f_spec hab).1
  have hc := (law.test hp hg).mp ((hgcd _ hp).mpr (Nat.lt_of_not_ge h))
  apply Nat.lt_irrefl (f (a+b))
  apply (law.test hp hab).mpr
  intro d hd ht
  obtain ⟨h1,h2⟩ := Nat.dvd_gcd_iff.mp (hc d hd ht)
  exact Nat.dvd_add h1 h2

end ExtremalNumbers

end BinaryDiscrepancy
