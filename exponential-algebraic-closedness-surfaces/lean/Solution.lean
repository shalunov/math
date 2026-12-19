module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Push
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Exp
@[expose] public section

/- Rows -/

/- Integer rows on the additive group and on the actual complex torus. -/
noncomputable section
namespace EAC
variable {n k l : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Row (n : ℕ) := Fin n → ℤ
abbrev Rows (k n : ℕ) := Matrix (Fin k) (Fin n) ℤ
abbrev Point (n : ℕ) := Vec n × Vec n
def Torus (y : Vec n) : Prop := ∀ i, y i ≠ 0
def expo (x : Vec n) : Vec n := fun i => Complex.exp (x i)
def lin (a : Row n) (x : Vec n) := ∑ i, (a i : ℂ) * x i
def chi (a : Row n) (y : Vec n) := ∏ i, y i ^ a i
def addMap (A : Rows k n) (x : Vec n) : Vec k := fun i => lin (A i) x
def monMap (A : Rows k n) (y : Vec n) : Vec k := fun i => chi (A i) y
def pairMap (A : Rows k n) (p : Point n) : Point k := (addMap A p.1, monMap A p.2)
def graph (x : Vec n) : Point n := (x, expo x)

theorem expo_torus (x : Vec n) : Torus (expo x) := fun i => Complex.exp_ne_zero (x i)
theorem mon_torus (A : Rows k n) {y : Vec n} (hy : Torus y) :
    Torus (monMap A y) :=
  by
    intro i
    unfold monMap chi
    exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero (A i j) (hy j)

theorem chi_expo (a : Row n) (x : Vec n) :
    chi a (expo x) = Complex.exp (lin a x) := by
  simp [chi, lin, expo, Complex.exp_sum, Complex.exp_int_mul]

theorem graph_map (A : Rows k n) (x : Vec n) :
    pairMap A (graph x) = graph (addMap A x) :=
  Prod.ext rfl (funext fun i => chi_expo (A i) x)

theorem add_comp (B : Rows l k) (A : Rows k n) (x : Vec n) :
    addMap (B * A) x = addMap B (addMap A x) := by
  funext i
  simp only [addMap, lin, Matrix.mul_apply, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem mon_comp (B : Rows l k) (A : Rows k n) {y : Vec n} (hy : Torus y) :
    monMap (B * A) y = monMap B (monMap A y) := by
  funext i
  simp only [monMap, chi, Matrix.mul_apply]
  conv_rhs => enter [2, j]; rw [← Finset.prod_zpow]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  suffices ∀ s : Finset (Fin k), y j ^ (∑ x ∈ s, B i x * A x j) =
      ∏ x ∈ s, (y j ^ A x j) ^ B i x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (hy j), ih,
        mul_comm (B i a), zpow_mul]

@[simp] theorem add_one (x : Vec n) : addMap 1 x = x := by
  funext i
  simp [addMap, lin, Matrix.one_apply]
@[simp] theorem mon_one (y : Vec n) : monMap 1 y = y := by
  funext i
  simp [monMap, chi, Matrix.one_apply]

theorem pair_comp (B : Rows l k) (A : Rows k n) {p : Point n} (hp : Torus p.2) :
    pairMap (B * A) p = pairMap B (pairMap A p) :=
  Prod.ext (add_comp B A _) (mon_comp B A hp)

theorem graph_reflect (A : Rows k n) (B : Rows n k) (h : B * A = 1)
    (p : Point n) (hp : Torus p.2) :
    pairMap A p = graph (addMap A p.1) ↔ p = graph p.1 := by
  constructor
  · intro hq
    have ht := congrArg (pairMap B) hq
    rw [← pair_comp B A hp, graph_map, ← add_comp, h, add_one] at ht
    simpa [pairMap] using ht
  · intro he
    exact (congrArg (pairMap A) he).trans (graph_map A p.1)
end EAC

end


/- Geometry -/

noncomputable section
namespace EAC
variable {n k d : ℕ} {ι α : Type}

/-- Complex polynomial functions, given by the generating operations. -/
inductive Poly : ((ι → ℂ) → ℂ) → Prop
  | c (z : ℂ) : Poly (fun _ => z)
  | x (i : ι) : Poly (fun p => p i)
  | add {f g} : Poly f → Poly g → Poly (fun p => f p + g p)
  | mul {f g} : Poly f → Poly g → Poly (fun p => f p * g p)

theorem Poly.neg {f : (ι → ℂ) → ℂ} (h : Poly f) : Poly (fun p => -f p) := by
  simpa only [neg_one_mul] using (Poly.c (-1)).mul h

theorem Poly.sub {f g : (ι → ℂ) → ℂ} (h : Poly f) (j : Poly g) :
    Poly (fun p => f p - g p) := by
  simpa only [sub_eq_add_neg] using h.add j.neg

theorem Poly.sq {f : (ι → ℂ) → ℂ} (h : Poly f) : Poly (fun p => f p ^ 2) := by
  simpa only [pow_two] using h.mul h

theorem Poly.comp {κ : Type} {f : (ι → ℂ) → ℂ} (h : Poly f)
    (g : (κ → ℂ) → ι → ℂ) (hg : ∀ i, Poly (fun p => g p i)) :
    Poly (fun p => f (g p)) := by
  induction h with
  | c z => exact Poly.c z
  | x i => exact hg i
  | add _ _ hf hj => exact hf.add hj
  | mul _ _ hf hj => exact hf.mul hj

abbrev Coord (n : ℕ) := Fin n ⊕ Fin n
def coords (p : Point n) : Coord n → ℂ := Sum.elim p.1 p.2

/-- Relative Zariski closedness inside the open torus chart.
    Clearing Laurent denominators leaves just polynomial tests. -/
def ClosedG (V : Set (Point n)) : Prop :=
  (∀ p ∈ V, Torus p.2) ∧ ∀ p : Point n, Torus p.2 →
    (∀ f, Poly f → (∀ q ∈ V, f (coords q) = 0) → f (coords p) = 0) → p ∈ V

/-- Nonempty with prime vanishing ideal. -/
def Irred (V : Set (Point n)) : Prop :=
  V.Nonempty ∧ ∀ f g, Poly f → Poly g →
    (∀ p ∈ V, f (coords p) * g (coords p) = 0) →
    (∀ p ∈ V, f (coords p) = 0) ∨ (∀ p ∈ V, g (coords p) = 0)

def Free (V : Set (Point n)) : Prop :=
  ∀ a : Row n, a ≠ 0 → ∀ c : ℂ,
    (∃ p ∈ V, lin a p.1 ≠ c) ∧ (∃ p ∈ V, chi a p.2 ≠ c)

/-- Full row rank over ℂ. For integral matrices this tests the same nonzero minors as over ℚ. -/
def Indep (A : Rows k n) : Prop :=
  Function.Surjective (addMap A)

def Dominant (V : Set α) (X : α → Vec d) : Prop :=
  ∀ f, Poly f → (∀ p ∈ V, f (X p) = 0) → ∀ t, f t = 0

/-- Coordinate-projection definition of dimension lower bounds.
    The d selected coordinates are algebraically independent. -/
def AtLeast (V : Set α) (X : α → ι → ℂ) (d : ℕ) : Prop :=
  ∃ s : Fin d ↪ ι, Dominant V (fun p i => X p (s i))

def AddDim (V : Set (Point n)) (e : ℕ) : Prop :=
  AtLeast V Prod.fst e ∧ ¬ AtLeast V Prod.fst (e+1)

def ProjectDim (V : Set (Point n)) (A : Rows k n) (d : ℕ) :=
  AtLeast V (fun p => coords (pairMap A p)) d

def Rotund (V : Set (Point n)) : Prop :=
  ∀ k, 0 < k → k ≤ n → ∀ A : Rows k n, Indep A → ProjectDim V A k

def Strict (V : Set (Point n)) : Prop :=
  Rotund V ∧ ∀ k, 0 < k → k < n → ∀ A : Rows k n, Indep A → ProjectDim V A (k+1)

def JointDense (V : Set (Point n)) : Prop :=
  ∀ f, Poly f → (∃ p ∈ V, f (coords p) ≠ 0) →
    ∃ x : Vec n, graph x ∈ V ∧ f (coords (graph x)) ≠ 0

def Hyp (V : Set (Point n)) : Prop :=
  ClosedG V ∧ Irred V ∧ Free V ∧ Rotund V

/-- The three proof obligations in the source theorem. These are propositions. -/
def ExistenceTarget : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ V : Set (Point n), Hyp V →
    ¬ AtLeast V Prod.fst 3 → ∃ x, graph x ∈ V

def CurveTarget : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ V : Set (Point n), Hyp V → AddDim V 1 → JointDense V

def StrictTarget : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ V : Set (Point n), Hyp V → AddDim V 2 → Strict V → JointDense V

theorem JointDense.exists_point {V : Set (Point n)} (h : JointDense V) (hne : V.Nonempty) :
    ∃ x, graph x ∈ V := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨x,hx,_⟩ := h _ (Poly.c 1) ⟨p,hp,one_ne_zero⟩
  exact ⟨x,hx⟩
end EAC

end


/- Fibers -/

noncomputable section
namespace EAC

scoped instance complexInfinite : Infinite ℂ :=
  Infinite.of_injective (fun i : ℕ => (i : ℂ)) Nat.cast_injective

def UP (f : ℂ → ℂ) : Prop := ∃ p : Polynomial ℂ, ∀ t, f t = p.eval t

namespace UP
variable {f g : ℂ → ℂ}
theorem c (z : ℂ) : UP (fun _ => z) := ⟨Polynomial.C z, by simp⟩
theorem x : UP (fun t => t) := ⟨Polynomial.X, by simp⟩
theorem add (hf : UP f) (hg : UP g) : UP (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, by simp [hp,hq]⟩
theorem sub (hf : UP f) (hg : UP g) : UP (fun t => f t - g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q, by simp [hp,hq]⟩
theorem mul (hf : UP f) (hg : UP g) : UP (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, by simp [hp,hq]⟩
theorem pow (hf : UP f) (k : ℕ) : UP (fun t => f t ^ k) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^k, by simp [hp]⟩
theorem prod {ι : Type} (s : Finset ι) (g : ι → ℂ → ℂ) (h : ∀ i, UP (g i)) :
    UP (fun t => ∏ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using c 1
  | @insert a s ha ih => simpa only [Finset.prod_insert ha] using (h a).mul ih

theorem ext_on (hf : UP f) (hg : UP g) {S : Set ℂ} (hS : S.Infinite)
    (h : ∀ t ∈ S, f t = g t) : ∀ t, f t = g t := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have e := Polynomial.eq_of_infinite_eval_eq p q (hS.mono (by
    intro t ht
    change p.eval t = q.eval t
    rw [← hp, ← hq, h t ht]))
  intro t
  rw [hp,hq,e]

theorem infinite_values {S : Set ℂ} (hS : S.Infinite)
    (h : ∀ c, ¬ {t ∈ S | f t = c}.Infinite) : (f '' S).Infinite := by
  intro fin
  have h' (c : ℂ) : {t ∈ S | f t = c}.Finite := by
    by_contra hc
    exact h c hc
  apply hS
  apply (fin.biUnion (t := fun c => {t ∈ S | f t = c}) fun c _ => h' c).subset
  intro t ht
  exact Set.mem_iUnion₂.mpr ⟨f t, ⟨t, ht, rfl⟩, ht, rfl⟩

theorem infinite_range (hf : UP f) (h : ¬ ∀ t, f t = f 0) : (Set.range f).Infinite := by
  rw [← Set.image_univ]
  apply infinite_values Set.infinite_univ
  intro v hv
  have he := hf.ext_on (c v) hv fun t ht => ht.2
  exact h fun t => (he t).trans (he 0).symm

theorem cofinite (hf : UP f) {S : Set ℂ} (hs : S.Finite)
    (h : ∀ t, t ∉ S → f t = 0) : ∀ t, f t = 0 :=
  hf.ext_on (c 0) (Set.infinite_univ.sdiff hs) fun t ht => h t ht.2

theorem product_zero (hf : UP f) (hg : UP g) (h : ∀ t, f t * g t = 0) :
    (∀ t, f t = 0) ∨ (∀ t, g t = 0) := by
  by_cases hz : {t | f t = 0}.Infinite
  · exact Or.inl (hf.ext_on (c 0) hz fun _ ht => ht)
  · exact Or.inr (hg.cofinite (Set.not_infinite.mp hz)
      fun t ht => (mul_eq_zero.mp (h t)).resolve_left ht)
end UP

theorem Poly.path {ι : Type} {f : (ι → ℂ) → ℂ} (hf : Poly f)
    (v : ℂ → ι → ℂ) (hv : ∀ i, UP (fun t => v t i)) : UP (fun t => f (v t)) := by
  induction hf with
  | c z => exact UP.c z
  | x i => exact hv i
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

variable {n : ℕ}
def part (a : Row n) (Y : ℂ → Vec n) (t : ℂ) : ℂ := ∏ i, Y t i ^ (a i).toNat

theorem part_up (a : Row n) {Y : ℂ → Vec n} (h : ∀ i, UP (fun t => Y t i)) :
    UP (part a Y) :=
  UP.prod Finset.univ (fun i t => Y t i ^ (a i).toNat) (fun i => (h i).pow _)

theorem chi_parts (a : Row n) (Y : ℂ → Vec n) (t : ℂ) (ht : Torus (Y t)) :
    chi a (Y t) = part a Y t / part (-a) Y t := by
  unfold chi part
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.neg_apply, ← zpow_natCast, ← zpow_sub₀ (ht i), Int.toNat_sub_toNat_neg]

theorem part_zero_iff (a : Row n) {Y : ℂ → Vec n} {i : Fin n} {t : ℂ}
    (ht : ∀ j, Y t j = 0 ↔ j = i) : part a Y t = 0 ↔ 0 < a i := by
  constructor
  · intro h
    by_contra hn
    apply (show part a Y t ≠ 0 from ?_) h
    unfold part
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    by_cases hj : j = i
    · subst j
      rw [show (a i).toNat = 0 by omega, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (mt (ht j).mp hj)
  · intro h
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (show Y t i ^ (a i).toNat = 0 by rw [(ht i).mpr rfl, zero_pow (by omega : (a i).toNat ≠ 0)])

/-- In every dimension, private zeros of polynomial coordinates force every
    nontrivial Laurent character to have infinite image on any infinite torus locus. -/
theorem infinite_character (Y : ℂ → Vec n) (hy : ∀ i, UP (fun t => Y t i))
    (hz : ∀ i, ∃ t, ∀ j, Y t j = 0 ↔ j = i)
    (S : Set ℂ) (hs : S.Infinite) (ht : ∀ t ∈ S, Torus (Y t))
    (a : Row n) (ha : a ≠ 0) : ((fun t => chi a (Y t)) '' S).Infinite := by
  apply UP.infinite_values hs
  intro c hc
  obtain ⟨s,hs',he⟩ := hc.nonempty
  have cn : c ≠ 0 := he ▸ (show chi a (Y s) ≠ 0 from
    Finset.prod_ne_zero_iff.mpr (fun j _ => zpow_ne_zero (a j) (ht s hs' j)))
  have heq := (part_up a hy).ext_on ((UP.c c).mul (part_up (-a) hy)) hc (by
    intro t h
    have e : chi a (Y t) = c := h.2
    rw [chi_parts a Y t (ht t h.1)] at e
    apply (div_eq_iff ?_).mp e
    unfold part
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ht t h.1 i))
  apply ha
  funext i
  obtain ⟨t,ht'⟩ := hz i
  have hh : 0 < a i ↔ 0 < -a i := by
    rw [← part_zero_iff a ht', heq t, mul_eq_zero, or_iff_right cn,
        part_zero_iff (-a) ht', Pi.neg_apply]
  change a i = 0
  omega
end EAC

end


/- Surface -/

noncomputable section
namespace EAC.MM

def X (z w : ℂ) : Vec 3 := ![z, w, z^2 - w^2]
def Y (z w u : ℂ) : Vec 3 := ![z-u, -w-u, u]
def pt (z w u : ℂ) : Point 3 := (X z w, Y z w u)
def V : Set (Point 3) :=
  {p | Torus p.2 ∧ p.1 2 = (p.1 0)^2 - (p.1 1)^2 ∧
       p.2 0 + p.2 2 = p.1 0 ∧ p.2 1 + p.2 2 = -p.1 1}

theorem pt_mem (z w u : ℂ) (h : Torus (Y z w u)) : pt z w u ∈ V :=
  ⟨h, rfl, sub_add_cancel z u, sub_add_cancel (-w) u⟩

theorem param {p : Point 3} (hp : p ∈ V) :
    pt (p.1 0) (p.1 1) (p.2 2) = p := by
  obtain ⟨_,hx,ha,hb⟩ := hp
  apply Prod.ext
  · funext i
    fin_cases i
    · rfl
    · rfl
    · exact hx.symm
  · funext i
    fin_cases i
    · exact (eq_sub_of_add_eq ha).symm
    · exact (eq_sub_of_add_eq hb).symm
    · rfl

theorem torus_values (z w : ℂ) : {u | Torus (Y z w u)}.Infinite := by
  apply (Set.infinite_univ.sdiff (((Set.finite_singleton (0 : ℂ)).insert (-w)).insert z)).mono
  intro u hu
  have hn : u ≠ z ∧ u ≠ -w ∧ u ≠ 0 := by simpa using hu.2
  change Torus (Y z w u)
  intro i
  fin_cases i
  · exact sub_ne_zero.mpr hn.1.symm
  · exact sub_ne_zero.mpr hn.2.1.symm
  · exact hn.2.2

theorem over (z w : ℂ) : ∃ p ∈ V, p.1 = X z w := by
  obtain ⟨u,hu⟩ := (torus_values z w).nonempty
  exact ⟨pt z w u, pt_mem z w u hu, rfl⟩

theorem closed : ClosedG V := by
  refine ⟨fun _ hp => hp.1, ?_⟩
  intro p ht h
  let x (i : Fin 3) := Poly.x (ι := Coord 3) (Sum.inl i)
  let y (i : Fin 3) := Poly.x (ι := Coord 3) (Sum.inr i)
  refine ⟨ht, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
  · exact h _ ((x 2).sub ((x 0).sq.sub (x 1).sq)) fun _ hq => sub_eq_zero.mpr hq.2.1
  · exact h _ (((y 0).add (y 2)).sub (x 0)) fun _ hq => sub_eq_zero.mpr hq.2.2.1
  · exact h _ (((y 1).add (y 2)).sub (x 1).neg) fun _ hq => sub_eq_zero.mpr hq.2.2.2

def seg (a b t : ℂ) := a + t * (b-a)
theorem seg_up (a b : ℂ) : UP (seg a b) :=
  (UP.c a).add (UP.x.mul (UP.c _))
@[simp] theorem seg0 (a b : ℂ) : seg a b 0 = a := by simp [seg]
@[simp] theorem seg1 (a b : ℂ) : seg a b 1 = b := by simp [seg]

theorem Xpath {z w : ℂ → ℂ} (hz : UP z) (hw : UP w) (i : Fin 3) :
    UP (fun t => X (z t) (w t) i) := by
  fin_cases i
  · exact hz
  · exact hw
  · exact (hz.pow 2).sub (hw.pow 2)

theorem Ypath {z w u : ℂ → ℂ} (hz : UP z) (hw : UP w) (hu : UP u) (i : Fin 3) :
    UP (fun t => Y (z t) (w t) (u t) i) := by
  fin_cases i
  · exact hz.sub hu
  · change UP (fun t => -w t - u t)
    simpa only [zero_sub] using ((UP.c 0).sub hw).sub hu
  · exact hu

theorem irreducible : Irred V := by
  obtain ⟨p,hp,_⟩ := over 0 0
  refine ⟨⟨p,hp⟩, ?_⟩
  intro f g hf hg hfg
  by_cases h : ∀ q ∈ V, f (coords q) = 0
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨a,ha,hfa⟩ := h
  intro b hb
  let z := seg (a.1 0) (b.1 0)
  let w := seg (a.1 1) (b.1 1)
  let u := seg (a.2 2) (b.2 2)
  let r := fun t => pt (z t) (w t) (u t)
  have r0 : r 0 = a := by simp only [r,z,w,u,seg0,param ha]
  have r1 : r 1 = b := by simp only [r,z,w,u,seg1,param hb]
  have hy : ∀ i, UP (fun t => (r t).2 i) := Ypath (seg_up _ _) (seg_up _ _) (seg_up _ _)
  have hc : ∀ i, UP (fun t => coords (r t) i) := by
    rintro (i|i)
    · exact Xpath (seg_up _ _) (seg_up _ _) i
    · exact hy i
  have hp' := UP.prod Finset.univ (fun i t => (r t).2 i) hy
  have hpa : (∏ i, (r 0).2 i) ≠ 0 := by
    rw [r0]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ha.1 i
  have hfa' : f (coords (r 0)) ≠ 0 := r0.symm ▸ hfa
  have hh := (hp'.mul (hf.path (fun t => coords (r t)) hc)).product_zero
    (hg.path (fun t => coords (r t)) hc) (by
      intro t
      rw [mul_assoc]
      by_cases hh : ∏ i, (r t).2 i = 0
      · rw [hh, zero_mul]
      · exact mul_eq_zero_of_right _ (hfg _ (pt_mem _ _ _ (fun i =>
          (Finset.prod_ne_zero_iff.mp hh) i (Finset.mem_univ i)))))
  have hgb := (hh.resolve_left (fun e => mul_ne_zero hpa hfa' (e 0))) 1
  rwa [r1] at hgb

theorem add_dim : AddDim V 2 := by
  constructor
  · refine ⟨Fin.castLEEmb (by decide : 2 ≤ 3), ?_⟩
    intro f _ hf t
    obtain ⟨p,hp,hx⟩ := over (t 0) (t 1)
    have e : (fun i : Fin 2 => p.1 (Fin.castLEEmb (by decide : 2 ≤ 3) i)) = t := by
      rw [hx]
      funext i
      fin_cases i <;> rfl
    exact e ▸ hf p hp
  · rintro ⟨s,hs⟩
    have hsur := Finite.surjective_of_injective s.injective
    obtain ⟨i,hi⟩ := hsur 0
    obtain ⟨j,hj⟩ := hsur 1
    obtain ⟨k,hk⟩ := hsur 2
    have h := hs _ ((Poly.x k).sub ((Poly.x i).sq.sub (Poly.x j).sq)) (by
      intro p hp
      simp only [hi,hj,hk]
      exact sub_eq_zero.mpr hp.2.1) (fun _ => 1)
    simp at h

def Equations (z w : ℂ) : Prop :=
  Complex.exp z + Complex.exp (z^2-w^2) = z ∧
  Complex.exp w + Complex.exp (z^2-w^2) = -w

theorem exponential_pair (x : Vec 3) :
    graph x ∈ V ↔ x = X (x 0) (x 1) ∧ Equations (x 0) (x 1) := by
  change (Torus (expo x) ∧ x 2 = x 0 ^ 2 - x 1 ^ 2 ∧
    Complex.exp (x 0) + Complex.exp (x 2) = x 0 ∧
    Complex.exp (x 1) + Complex.exp (x 2) = -x 1) ↔ _
  constructor
  · rintro ⟨_,ht,he⟩
    refine ⟨?_, ?_⟩
    · funext i
      fin_cases i
      · rfl
      · rfl
      · exact ht
    · rwa [ht] at he
  · rintro ⟨hx,he⟩
    have ht : x 2 = x 0 ^ 2 - x 1 ^ 2 := congrFun hx 2
    exact ⟨expo_torus _, ht, by rw [ht]; exact he⟩
end EAC.MM

end


/- Projection -/

noncomputable section
namespace EAC.MM

/-- Every nontrivial character has infinite values on every fiber with
    three distinct punctures. -/
theorem fiber (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) (hd : z ≠ -w)
    (m : Row 3) (hm : m ≠ 0) :
    ((fun u => chi m (Y z w u)) '' {u | Torus (Y z w u)}).Infinite := by
  refine infinite_character (Y z w) (Ypath (UP.c z) (UP.c w) UP.x) ?_
    _ (torus_values z w) (fun _ h => h) m hm
  intro i
  have hd' : z + w ≠ 0 := fun he => hd (eq_neg_of_add_eq_zero_left he)
  fin_cases i
  · refine ⟨z, ?_⟩
    intro j
    fin_cases j <;> simp [Y, sub_eq_zero, hd.symm, hz]
  · refine ⟨-w, ?_⟩
    intro j
    fin_cases j <;> simp [Y, hd', hw]
  · refine ⟨0, ?_⟩
    intro j
    fin_cases j <;> simp [Y, hz, hw]

theorem free : Free V := by
  intro m hm c
  constructor
  · by_contra! h
    have h' (z w : ℂ) : (m 0 : ℂ)*z + ((m 1 : ℂ)*w + (m 2 : ℂ)*(z^2-w^2)) = c := by
      obtain ⟨p,hp,hx⟩ := over z w
      have he := h p hp
      rw [hx] at he
      simpa [lin, X, Fin.sum_univ_succ] using he
    have h0 := h' 0 0
    have h1 := h' 1 0
    have h2 := h' (-1) 0
    have h3 := h' 0 1
    apply hm
    funext i
    change m i = 0
    suffices (m i : ℂ) = 0 by exact_mod_cast this
    fin_cases i
    · change (m 0 : ℂ) = 0
      linear_combination (h1 - h2) / 2
    · change (m 1 : ℂ) = 0
      linear_combination h3 + (h1 + h2) / 2 - 2 * h0
    · change (m 2 : ℂ) = 0
      linear_combination (h1 + h2) / 2 - h0
  · by_contra! h
    apply fiber 1 1 one_ne_zero one_ne_zero (by norm_num) m hm
    apply (Set.finite_singleton c).subset
    rintro _ ⟨u,hu,rfl⟩
    exact h (pt 1 1 u) (pt_mem _ _ _ hu)

theorem extend_two (F G : ℂ → ℂ → ℂ)
    (hf : ∀ z w : ℂ → ℂ, UP z → UP w → UP (fun t => F (z t) (w t)))
    (hg : ∀ z w : ℂ → ℂ, UP z → UP w → UP (fun t => G (z t) (w t)))
    (hne : ∃ z w, G z w ≠ 0)
    (h : ∀ z w, G z w ≠ 0 → F z w = 0) (z w : ℂ) : F z w = 0 := by
  obtain ⟨a,b,hab⟩ := hne
  have hh := (hg _ _ (seg_up a z) (seg_up b w)).product_zero
    (hf _ _ (seg_up a z) (seg_up b w)) (by
      intro t
      exact or_iff_not_imp_left.mpr (h _ _) |>.elim
        (fun he => mul_eq_zero_of_left he _) (fun he => mul_eq_zero_of_right _ he))
  simpa using (hh.resolve_left (fun he => hab (by simpa using he 0))) 1

/-- Translation-invariant polynomial functions vanishing on the paraboloid
    vanish everywhere if the group of translations contains a line. -/
theorem kernel_extension (F : Vec 3 → ℂ)
    (hf : ∀ x : ℂ → Vec 3, (∀ i, UP (fun t => x t i)) → UP (fun t => F (x t)))
    (d : Vec 3) (hd : d ≠ 0)
    (hinv : ∀ (x : Vec 3) (t : ℂ), F (x + t • d) = F x) (h : ∀ z w, F (X z w) = 0)
    (x : Vec 3) : F x = 0 := by
  let G := fun z w : ℂ => 2*z*d 0 - 2*w*d 1 - d 2
  have gn : ∃ z w, G z w ≠ 0 := by
    by_contra! hh
    apply hd
    have ha := hh 0 0
    have hb := hh 1 0
    have hc := hh 0 1
    unfold G at ha hb hc
    funext i
    fin_cases i
    · change d 0 = 0
      linear_combination (hb - ha) / 2
    · change d 1 = 0
      linear_combination (ha - hc) / 2
    · change d 2 = 0
      linear_combination -ha
  have key (z w : ℂ) (hg : G z w ≠ 0) (v : ℂ) : F ![z,w,v] = 0 := by
    let q := fun t : ℂ => (z + t*d 0)^2 - (w + t*d 1)^2 - t*d 2
    have hq : UP q :=
      ((((UP.c z).add (UP.x.mul (UP.c _))).pow 2).sub
        (((UP.c w).add (UP.x.mul (UP.c _))).pow 2)).sub (UP.x.mul (UP.c _))
    have hqi : (Set.range q).Infinite := hq.infinite_range (by
      intro he
      have h1 := he 1
      have h2 := he (-1)
      unfold q at h1 h2
      apply hg
      unfold G
      linear_combination (h1 - h2) / 2)
    have hfv : UP (fun t => F ![z,w,t]) := by
      apply hf (fun t => ![z,w,t])
      intro i
      fin_cases i
      · exact UP.c _
      · exact UP.c _
      · exact UP.x
    apply hfv.ext_on (UP.c 0) hqi _ v
    rintro _ ⟨t,rfl⟩
    have he : (![z,w,q t] : Vec 3) + t • d = X (z + t*d 0) (w + t*d 1) := by
      funext i
      fin_cases i <;> simp [q,X]
    rw [← hinv _ t, he, h]
  have he : x = ![x 0,x 1,x 2] := by funext i; fin_cases i <;> rfl
  rw [he]
  refine extend_two (fun z w => F ![z,w,x 2]) G ?_ ?_ gn (fun z w hg => key z w hg _) _ _
  · intro z w hz hw
    apply hf (fun t => ![z t, w t, x 2])
    intro i
    fin_cases i
    · exact hz
    · exact hw
    · exact UP.c _
  · intro z w hz hw
    exact ((((UP.c 2).mul hz).mul (UP.c _)).sub
      (((UP.c 2).mul hw).mul (UP.c _))).sub (UP.c _)

def linearRows {k : ℕ} (A : Rows k 3) : Vec 3 →ₗ[ℂ] Vec k where
  toFun := addMap A
  map_add' x y := by
    funext i
    simp [addMap,lin,mul_add,Finset.sum_add_distrib]
  map_smul' t x := by
    funext i
    simp [addMap,lin,Finset.mul_sum,mul_left_comm]

theorem linpath (m : Row 3) (x : ℂ → Vec 3) (h : ∀ i, UP (fun t => x t i)) :
    UP (fun t => lin m (x t)) := by
  simpa [lin, Fin.sum_univ_succ] using
    ((UP.c (m 0)).mul (h 0)).add (((UP.c (m 1)).mul (h 1)).add ((UP.c (m 2)).mul (h 2)))

end EAC.MM

end


/- Rotund -/

noncomputable section
namespace EAC

variable {n k r : ℕ} {ι α : Type}
theorem AtLeast.down {V : Set α} {X : α → ι → ℂ} (h : AtLeast V X k) (le : r ≤ k) :
    AtLeast V X r := by
  obtain ⟨s,hs⟩ := h
  let e := Fin.castLEEmb le
  refine ⟨e.trans s, ?_⟩
  intro f hf hh t
  let g := fun y : Vec k => fun i => y (e i)
  have ht : g (Function.extend e t (fun _ => 0)) = t :=
    funext fun i => e.injective.extend_apply _ _ _
  have hp := hf.comp g (fun i => Poly.x _)
  have hc := hs _ hp hh (Function.extend e t (fun _ => 0))
  rwa [ht] at hc

namespace MM

def append {β : Type} (v : Fin r → β) (c : β) : Fin (r+1) → β :=
  Fin.snoc (α := fun _ => β) v c
@[simp] theorem app_first {β : Type} (v : Fin r → β) (c : β) (i : Fin r) :
    append v c i.castSucc = v i := Fin.snoc_castSucc _ _ _
@[simp] theorem app_last {β : Type} (v : Fin r → β) (c : β) :
    append v c (Fin.last r) = c := Fin.snoc_last _ _

theorem app_up (a : ℂ → Vec r) (b : ℂ → ℂ) (ha : ∀ i, UP (fun t => a t i)) (hb : UP b)
    (i : Fin (r+1)) : UP (fun t => append (a t) (b t) i) := by
  induction i using Fin.lastCases with
  | last => simpa using hb
  | cast i => simpa using ha i

/-- Each surjective additive system of one or two rows and *any* nonzero
    character are jointly dominant on the incidence variety. -/
theorem paired_dominant (A : Rows r 3) (hr : r < 3) (ha : Indep A)
    (m : Row 3) (hm : m ≠ 0) :
    Dominant V (fun p => append (addMap A p.1) (chi m p.2)) := by
  intro f hf h t
  let M := linearRows A
  have hker : M.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simpa [Vec,Module.finrank_pi] using hr)
  obtain ⟨d,hkd,hd⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hmd : M d = 0 := LinearMap.mem_ker.mp hkd
  let c := t (Fin.last r)
  let F := fun x => f (append (M x) c)
  have hp (x : ℂ → Vec 3) (hx : ∀ i, UP (fun t => x t i)) : UP (fun t => F (x t)) :=
    hf.path _ (app_up (fun t => M (x t)) (fun _ => c)
      (fun i => linpath (A i) x hx) (UP.c c))
  have inv (x : Vec 3) (v : ℂ) : F (x + v • d) = F x := by
    simp [F, map_add, map_smul, hmd]
  have base (z w : ℂ) : F (X z w) = 0 := by
    refine extend_two (fun z w => F (X z w)) (fun z w => z*w*(z - -w))
      (fun z w hz hw => hp _ (Xpath hz hw)) ?_ ⟨1,1, by norm_num⟩ ?_ z w
    · intro z w hz hw
      simpa only [sub_neg_eq_add] using (hz.mul hw).mul (hz.add hw)
    intro a b hab
    obtain ⟨hab',hne⟩ := mul_ne_zero_iff.mp hab
    obtain ⟨haz,hbz⟩ := mul_ne_zero_iff.mp hab'
    have hi := fiber a b haz hbz (sub_ne_zero.mp hne) m hm
    have hu := hf.path _ (app_up (fun _ => M (X a b)) (fun u => u)
      (fun _ => UP.c _) UP.x)
    apply hu.ext_on (UP.c 0) hi _ c
    rintro _ ⟨u,ht,rfl⟩
    exact h (pt a b u) (pt_mem a b u ht)
  obtain ⟨x,hx⟩ := ha (fun i => t i.castSucc)
  have e : append (M x) c = t := by
    change append (addMap A x) c = t
    rw [hx]
    funext i
    induction i using Fin.lastCases with
    | last => exact app_last _ _
    | cast i => exact app_first _ _ _
  rw [← e]
  exact kernel_extension F hp d hd inv base x

def select (s : Fin r ↪ Fin k) (j : Fin k) : Fin (r+1) ↪ Coord k where
  toFun := append (fun i => Sum.inl (s i)) (Sum.inr j)
  inj' := by
    intro a b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp

theorem projection (A : Rows k 3) (ha : Indep A) (s : Fin r ↪ Fin k) (hr : r < 3)
    (j : Fin k) : ProjectDim V A (r+1) := by
  let B : Rows r 3 := Matrix.of fun i => A (s i)
  have hb : Indep B := by
    intro t
    obtain ⟨x,hx⟩ := ha (Function.extend s t (fun _ => 0))
    refine ⟨x, ?_⟩
    funext i
    exact (congrFun hx (s i)).trans (s.injective.extend_apply _ _ _)
  have hm : A j ≠ 0 := by
    obtain ⟨x,hx⟩ := ha (fun _ => 1)
    intro h
    have he : lin (A j) x = 1 := congrFun hx j
    simp [h,lin] at he
  refine ⟨select s j, ?_⟩
  have e (p : Point 3) :
      (fun i => coords (pairMap A p) (select s j i)) =
      append (addMap B p.1) (chi (A j) p.2) := by
    funext i
    change coords (pairMap A p) (append (fun i => Sum.inl (s i)) (Sum.inr j) i) = _
    induction i using Fin.lastCases <;> simp only [app_last,app_first] <;> rfl
  intro f hf hh
  exact paired_dominant B hr hb _ hm f hf fun p hp => (congrArg f (e p)).symm.trans (hh p hp)

theorem strict : Strict V := by
  have small (k : ℕ) (h : 0 < k) (hk : k < 3) (A : Rows k 3) (ha : Indep A) :
      ProjectDim V A (k+1) :=
    projection A ha (Function.Embedding.refl _) hk ⟨0,h⟩
  refine ⟨?_, small⟩
  intro k h hk A ha
  rcases hk.eq_or_lt with rfl | lt
  · exact projection A ha (Fin.castLEEmb (by decide : 2 ≤ 3)) (by decide) 0
  · exact AtLeast.down (small k h lt A ha) (Nat.le_succ k)

theorem hypotheses : Hyp V ∧ AddDim V 2 ∧ Strict V :=
  ⟨⟨closed,irreducible,free,strict.1⟩,add_dim,strict⟩

theorem density_of_strict_target (input : StrictTarget) :
    ∀ f, Poly f → (∃ p ∈ V, f (coords p) ≠ 0) →
    ∃ z w, Equations z w ∧ f (coords (graph (X z w))) ≠ 0 := by
  intro f hf hn
  obtain ⟨x,hx,he⟩ := input 3 (by decide) V hypotheses.1 add_dim strict f hf hn
  obtain ⟨hxx,eqs⟩ := (exponential_pair x).mp hx
  exact ⟨x 0,x 1,eqs, by rw [← hxx]; exact he⟩

theorem existence_of_existence_target (input : ExistenceTarget) :
    ∃ z w, Equations z w := by
  obtain ⟨x,hx⟩ := input 3 (by decide) V hypotheses.1 add_dim.2
  exact ⟨_,_,((exponential_pair x).mp hx).2⟩
end MM
end EAC

end


/- Ax -/

noncomputable section
namespace EAC

/-- Differential Ax input, expressed using independent coordinates in the
    generated field and a lower-rank witness for the derivative matrix.
    The field of constants is exactly the image of C. -/
def DifferentialAx : Prop :=
  ∀ (C K I : Type) [Field C] [Field K] [CharZero K] [Algebra C K]
    (D : I → Derivation C K K),
    (∀ z : K, (∀ i, D i z = 0) ↔ ∃ c : C, z = algebraMap C K c) →
    ∀ (n : ℕ) (x y : Fin n → K),
    (∀ j, y j ≠ 0) → (∀ i j, D i (y j) = y j * D i (x j)) →
    (∀ a : Row n, (∀ i, D i (∑ j, (a j : K) * x j) = 0) → a = 0) →
    ∀ (h : ℕ) (s : Fin h → Fin n), LinearIndependent K (fun j i => D i (x (s j))) →
      ∃ t : Fin (n+h) → Coord n, AlgebraicIndependent C (fun j => Sum.elim x y (t j))

/-- The one-derivation use on a period germ after choosing complementary
    coordinates. No conclusion about the numerical values of exp is involved. -/
theorem ax_germ (ax : DifferentialAx)
    (K : Type) [Field K] [CharZero K] [Algebra ℂ K] (D : Derivation ℂ K K)
    (consts : ∀ z : K, D z = 0 ↔ ∃ c : ℂ, z = algebraMap ℂ K c)
    {n : ℕ} (x y : Fin n → K) (hy : ∀ j, y j ≠ 0)
    (hlog : ∀ j, D (y j) = y j * D (x j))
    (hlin : ∀ a : Row n, D (∑ j, (a j : K) * x j) = 0 → a = 0)
    (j : Fin n) (hj : D (x j) ≠ 0) :
    ∃ t : Fin (n+1) → Coord n, AlgebraicIndependent ℂ (fun i => Sum.elim x y (t i)) := by
  apply ax ℂ K Unit (fun _ => D) (by intro z; simpa using consts z)
    n x y hy (fun _ => hlog) (fun a h => hlin a (h ())) 1 (fun _ => j)
  apply linearIndependent_unique_iff.mpr
  intro h
  exact hj (congrFun h ())

/-- The transverse dimension calculation in the ordinary test. -/
theorem ordinary_intersection_zero {n c h a b t : ℕ} (hc : c ≤ n)
    (ax_lower : n - c + h ≤ t) (fiber_upper : t + a + b ≤ n)
    (dimension_test : c ≤ a + b) : h = 0 := by omega

/-- The dimension squeeze on a generic slice, before applying Ax again
    to the new exponentials. -/
theorem leaf_dimensions {a f d t : ℕ} (hf : f ≤ a) (hd : 1 ≤ d)
    (ax_lower : a - f + d ≤ t) (ambient : t ≤ a+1)
    (strict_fiber : 0 < f → t ≤ a-f) :
    f = 0 ∧ d = 1 ∧ t = a+1 := by omega
end EAC

end


/- Reduction -/

noncomputable section
namespace EAC

variable {n k : ℕ}
def Fold (V : Set (Point n)) : Prop :=
  AtLeast V coords n ∧ ¬ AtLeast V coords (n+1)

def Sat (A : Rows k n) := ∃ B : Rows n k, A * B = 1
def Tight (V : Set (Point n)) (A : Rows k n) :=
  0 < k ∧ k < n ∧ Indep A ∧ Sat A ∧ ¬ ProjectDim V A (k+1)

/-- Joint coordinates of the full additive vector and the selected characters. -/
def joint (A : Rows k n) (p : Point n) : Fin n ⊕ Fin k → ℂ :=
  Sum.elim p.1 (monMap A p.2)

def imageClosure (V : Set (Point n)) (A : Rows k n) : Set (Point k) :=
  {p | Torus p.2 ∧ ∀ f, Poly f → (∀ q ∈ V, f (coords (pairMap A q)) = 0) →
    f (coords p) = 0}

def Full (V : Set (Point n)) (A : Rows k n) :=
  Tight V A ∧ ¬ AtLeast V (joint A) (k+1)

/-- A principal open in the projected variety over which there is a lift
    and all complementary toric coordinates are unrestricted. -/
def Cylinder (V : Set (Point n)) (A : Rows k n) :=
  ∃ f, Poly f ∧ (∃ p ∈ imageClosure V A, f (coords p) ≠ 0) ∧
    ∀ p ∈ imageClosure V A, f (coords p) ≠ 0 →
      ∃ x, addMap A x = p.1 ∧ ∀ y, Torus y → monMap A y = p.2 → (x,y) ∈ V

theorem lift_cylinder {V : Set (Point n)} {A : Rows k n}
    (hc : Cylinder V A) (hd : JointDense (imageClosure V A)) : ∃ x, graph x ∈ V := by
  obtain ⟨f,hf,hn,hh⟩ := hc
  obtain ⟨v,hv,he⟩ := hd f hf hn
  obtain ⟨x,hx,hy⟩ := hh _ hv he
  refine ⟨x,hy _ (expo_torus x) ?_⟩
  change addMap A x = v at hx
  change monMap A (expo x) = expo v
  exact (congrArg Prod.snd (graph_map A x)).trans (congrArg expo hx)

/-- All unproved geometric input for the dimension descent. No exponential
    solvability assertions occur here. The last field uses transitivity
    of algebraicity over an additive image of dimension two. -/
structure GeometryInput : Prop where
  positive : ∀ {n : ℕ} {V : Set (Point n)}, 0 < n → Hyp V → AtLeast V Prod.fst 1
  slice : ∀ {n e : ℕ} {V : Set (Point n)}, 0 < n → Hyp V → AddDim V e → e ≤ 2 →
    ∀ f, Poly f → (∃ p ∈ V, f (coords p) ≠ 0) →
      ∃ W ⊆ V, Hyp W ∧ Fold W ∧ AddDim W e ∧ (Strict V → Strict W) ∧
        ∃ p ∈ W, f (coords p) ≠ 0
  saturated : ∀ {n : ℕ} {V : Set (Point n)}, Hyp V → ¬ Strict V →
    ∃ k, ∃ A : Rows k n, Tight V A
  image : ∀ {n k : ℕ} {V : Set (Point n)} {A : Rows k n},
    Hyp V → Fold V → AddDim V 2 → Tight V A →
    Hyp (imageClosure V A) ∧ Fold (imageClosure V A) ∧
    (AddDim (imageClosure V A) 1 ∨ AddDim (imageClosure V A) 2)
  fiber : ∀ {n k : ℕ} {V : Set (Point n)} {A : Rows k n},
    Hyp V → Fold V → AddDim V 2 → Tight V A → AtLeast V (joint A) (k+1) →
    ¬ AtLeast V (joint A) (k+2) ∧ AddDim (imageClosure V A) 1
  product : ∀ {n k : ℕ} {V : Set (Point n)} {A : Rows k n},
    Hyp V → Fold V → AddDim V 2 → Full V A → Cylinder V A
  compose : ∀ {n k r : ℕ} {V : Set (Point n)} {A : Rows k n} {B : Rows r k},
    Hyp V → Fold V → AddDim V 2 → Full V A →
    AddDim (imageClosure V A) 2 → Full (imageClosure V A) B → Full V (B*A)

/-- The source's relative theorem restricted to the maximal tight case
    used in the proof. Every larger proper projection is then strict. -/
def RelativeInput : Prop :=
  ∀ {n k : ℕ} {V : Set (Point n)} {A : Rows k n},
    Hyp V → Fold V → AddDim V 2 → Tight V A →
    AtLeast V (joint A) (k+1) → ¬ AtLeast V (joint A) (k+2) →
    (∀ r, k < r → ∀ B : Rows r n, ¬ Tight V B) →
    JointDense (imageClosure V A) → JointDense V

def CurveFoldInput : Prop :=
  ∀ {n : ℕ} {V : Set (Point n)}, 0 < n → Hyp V → Fold V → AddDim V 1 → JointDense V
def StrictFoldInput : Prop :=
  ∀ {n : ℕ} {V : Set (Point n)}, 0 < n → Hyp V → Fold V → AddDim V 2 → Strict V → JointDense V

theorem low_defect_density (g : GeometryInput) (c : CurveFoldInput)
    (s : StrictFoldInput) (rel : RelativeInput) {V : Set (Point n)}
    (hn : 0 < n) (hv : Hyp V) (hf : Fold V) (he : AddDim V 2)
    (low : ∀ k, ∀ A : Rows k n, ¬ Full V A) : JointDense V := by
  classical
  by_cases h : Strict V
  · exact s hn hv hf he h
  obtain ⟨r,B,hB⟩ := g.saturated hv h
  let P (m : ℕ) := ∃ k, ∃ A : Rows k n, Tight V A ∧ m = n-k
  have hex : ∃ m, P m := ⟨_,r,B,hB,rfl⟩
  obtain ⟨k,A,hA,hk⟩ := Nat.find_spec hex
  have hmax : ∀ r, k < r → ∀ B : Rows r n, ¬ Tight V B := by
    intro l hl C hC
    have hle := Nat.find_min' hex (show P (n-l) from ⟨l,C,hC,rfl⟩)
    have := hC.2.1
    omega
  have hdim : AtLeast V (joint A) (k+1) := by
    by_contra hbad
    exact low k A ⟨hA,hbad⟩
  obtain ⟨hu,ha⟩ := g.fiber hv hf he hA hdim
  obtain ⟨hw,hwf,_⟩ := g.image hv hf he hA
  exact rel hv hf he hA hdim hu hmax (c hA.1 hw hwf ha)

theorem surface_fold_exists (g : GeometryInput) (c : CurveFoldInput)
    (s : StrictFoldInput) (rel : RelativeInput) {V : Set (Point n)}
    (hn : 0 < n) (hv : Hyp V) (hf : Fold V) (he : AddDim V 2) :
    ∃ x, graph x ∈ V := by
  classical
  by_cases hex : ∃ k, ∃ A : Rows k n, Full V A
  · obtain ⟨A,hA⟩ := Nat.find_spec hex
    obtain ⟨hw,hwf,hw12⟩ := g.image hv hf he hA.1
    apply lift_cylinder (g.product hv hf he hA)
    rcases hw12 with hc | hs
    · exact c hA.1.1 hw hwf hc
    apply low_defect_density g c s rel hA.1.1 hw hwf hs
    intro r B hB
    have hcomp := g.compose hv hf he hA hs hB
    have hle := Nat.find_min' hex (show ∃ C : Rows r n, Full V C from ⟨_,hcomp⟩)
    exact Nat.not_lt_of_ge hle hB.1.2.1
  · exact (low_defect_density g c s rel hn hv hf he
      (fun k A h => hex ⟨k,A,h⟩)).exists_point hv.2.1.1

/-- Assembly preserves the difference between paired density and mere
    existence. The geometric and analytic obligations are explicit inputs. -/
theorem reduction (g : GeometryInput) (c : CurveFoldInput)
    (s : StrictFoldInput) (rel : RelativeInput) :
    ExistenceTarget ∧ CurveTarget ∧ StrictTarget := by
  have hc : CurveTarget := by
    intro n hn V hv he f hp hne
    obtain ⟨W,hw,hwv,hwf,hwe,_,hnw⟩ := g.slice hn hv he (by decide) f hp hne
    obtain ⟨x,hx,hfx⟩ := c hn hwv hwf hwe f hp hnw
    exact ⟨x,hw hx,hfx⟩
  have hs : StrictTarget := by
    intro n hn V hv he hst f hp hne
    obtain ⟨W,hw,hwv,hwf,hwe,hws,hnw⟩ := g.slice hn hv he (by decide) f hp hne
    obtain ⟨x,hx,hfx⟩ := s hn hwv hwf hwe (hws hst) f hp hnw
    exact ⟨x,hw hx,hfx⟩
  refine ⟨?_,hc,hs⟩
  intro n hn V hv he
  by_cases h : AtLeast V Prod.fst 2
  · obtain ⟨p,hp⟩ := hv.2.1.1
    obtain ⟨W,hw,hwv,hwf,hwe,_⟩ := g.slice hn hv (show AddDim V 2 from ⟨h,he⟩)
      (by decide) _ (Poly.c 1) ⟨p,hp,one_ne_zero⟩
    obtain ⟨x,hx⟩ := surface_fold_exists g c s rel hn hwv hwf hwe
    exact ⟨x,hw hx⟩
  · exact (hc n hn V hv ⟨g.positive hn hv,h⟩).exists_point hv.2.1.1
end EAC

end


/- Counts -/

noncomputable section
namespace EAC
variable {n : ℕ}

/-- Region for the support-sensitive bound (2). A is an integral basis of
    the rational span of the exponent differences. -/
def region {k : ℕ} (A : Rows k n) (R M : ℝ) (x : Vec n) : Prop :=
  ‖addMap A x‖ ≤ R ∧ ‖x‖ ≤ R ^ M

/-- The simultaneous lower and upper estimates needed from the curve analysis.
    The lower test counts distinct points. The upper bound on finite subsets
    works without assuming a priori that the exceptional locus is finite. -/
def CurveEstimates : Prop :=
  ∀ {n : ℕ} {V : Set (Point n)}, 0 < n → Hyp V → Fold V → AddDim V 1 →
    ∀ f, Poly f → (∃ p ∈ V, f (coords p) ≠ 0) →
    ∃ (k : ℕ) (A : Rows k n) (M c B : ℝ),
      1 ≤ M ∧ 0 < c ∧ 0 < B ∧
      (∀ H : ℝ, ∃ R : ℝ, H ≤ R ∧
        ∃ s : Finset (Vec n), c*R ≤ s.card ∧ ∀ x ∈ s, graph x ∈ V ∧ region A R M x) ∧
      (∀ R : ℝ, 2 ≤ R → ∀ s : Finset (Vec n),
        (∀ x ∈ s, graph x ∈ V ∧ region A R M x ∧ f (coords (graph x)) = 0) →
          (s.card : ℝ) ^ 4 ≤ B * R ^ (3 : ℕ))

/-- Use epsilon = 1/4 in the upper bound and raise it to the fourth power. -/
theorem curve_of_estimates (input : CurveEstimates) : CurveFoldInput := by
  intro n V hn hv hf he f hp hne
  obtain ⟨k,A,M,c,B,_,hc,_,lower,upper⟩ := input hn hv hf he f hp hne
  obtain ⟨R,hR,s,hs,ht⟩ := lower (max 2 (B/c^4+1))
  obtain ⟨hr,hm⟩ := max_le_iff.mp hR
  have hr' : 0 < R := by linarith
  have hbig : B < R * c^4 := (div_lt_iff₀ (by positivity : 0 < c^4)).mp (by linarith)
  by_contra! bad
  have hu := upper R hr s (fun x hx =>
    ⟨(ht x hx).1,(ht x hx).2,bad x (ht x hx).1⟩)
  have hl := pow_le_pow_left₀ (by positivity) hs 4
  have hlt := mul_lt_mul_of_pos_right hbig (by positivity : 0 < R^3)
  linarith

/-- Finite local zero mass with multiplicities at the last (fast) stage.
    Each index represents one unit of order. The map need not be injective. -/
def MassAt (V : Set (Point n)) (x : ℝ → Vec 2 → Vec n) (O : Set (Vec 2))
    (f : (Coord n → ℂ) → ℂ) (k l : ℕ) (c t : ℝ) : Prop :=
  ∃ (N : ℕ) (w : Fin N → Vec 2),
    (∀ i, w i ∈ O ∧ graph (x t (w i)) ∈ V) ∧
    c ≤ t^(k+l) * (N : ℝ) ∧
    ∀ I : Finset (Fin N), (∀ i ∈ I, f (coords (graph (x t (w i)))) = 0) →
      t^(k+l) * (I.card : ℝ) < c

def PatchLift (V : Set (Point n)) (x : ℝ → Vec 2 → Vec n) (O : Set (Vec 2)) :=
  ∀ f, Poly f → (∃ p ∈ V, f (coords p) ≠ 0) →
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ∃ w ∈ O, graph (x t w) ∈ V ∧ f (coords (graph (x t w))) ≠ 0

def PositiveMass (V : Set (Point n)) (x : ℝ → Vec 2 → Vec n)
    (O : Set (Vec 2)) (k l : ℕ) : Prop :=
  0 < k ∧ k < l ∧ ∀ f, Poly f → (∃ p ∈ V, f (coords p) ≠ 0) →
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → MassAt V x O f k l c t

theorem lift_of_mass {V : Set (Point n)} {x : ℝ → Vec 2 → Vec n} {O : Set (Vec 2)}
    {k l : ℕ} (h : PositiveMass V x O k l) : PatchLift V x O := by
  intro f hf hne
  obtain ⟨c,t₀,_,ht,hu⟩ := h.2.2 f hf hne
  refine ⟨t₀,ht,?_⟩
  intro t ht' htt
  obtain ⟨N,w,hw,lo,hi⟩ := hu t ht' htt
  by_contra! bad
  have h' := hi Finset.univ (fun i _ => bad (w i) (hw i).1 (hw i).2)
  simp only [Finset.card_univ,Fintype.card_fin] at h'
  exact (not_lt_of_ge lo) h'

theorem density_of_lift {V : Set (Point n)} {x : ℝ → Vec 2 → Vec n} {O : Set (Vec 2)}
    (h : PatchLift V x O) : JointDense V := by
  intro f hf hne
  obtain ⟨t₀,ht,hu⟩ := h f hf hne
  obtain ⟨w,_,hw,he⟩ := hu (t₀/2) (by linarith) (by linarith)
  exact ⟨_,hw,he⟩
end EAC

end


/- Bounds -/

noncomputable section
namespace EAC.MM.Local
open Complex
set_option maxHeartbeats 900000

def a : ℂ := ⟨2990/10000,14035/10000⟩
def b : ℂ := ⟨-6147/10000,-479/10000⟩
def c : ℂ := ⟨745/10000,738/10000⟩
def q (p : ℂ × ℂ) := p.1^2 - p.2^2
def o : ℂ × ℂ := (a,b)

theorem boundA : ‖a‖ ≤ 1.45 := by
  rw [norm_def, Real.sqrt_le_iff]
  norm_num [a, normSq_apply]
theorem boundB : ‖b‖ ≤ 0.65 := by
  rw [norm_def, Real.sqrt_le_iff]
  norm_num [b, normSq_apply]
theorem boundQ : ‖q o‖ ≤ 2.4 := by
  rw [norm_def, Real.sqrt_le_iff]
  norm_num [q,o,a,b,normSq_apply,pow_two,mul_re,mul_im]

def partialExp (z : ℂ) := ∑ m ∈ Finset.range 12, z^m / (m.factorial : ℂ)
theorem eval_error {z w : ℂ} (h : ‖z‖ ≤ 2.4) (e : ‖partialExp z - w‖ ≤ 0.0007) :
    ‖exp z - w‖ ≤ 0.001 := by
  have hh := Complex.exp_bound' (x := z) (n := 12) (by norm_num; linarith)
  have ht : ‖exp z - partialExp z‖ ≤ 0.0003 := by
    apply hh.trans
    have hp := pow_le_pow_left₀ (norm_nonneg _) h 12
    norm_num [Nat.factorial] at hp ⊢
    linarith
  have tri := norm_sub_le (exp z - partialExp z) (w - partialExp z)
  rw [sub_sub_sub_cancel_right, norm_sub_rev w] at tri
  linarith


private theorem horner (z : ℂ) :
    partialExp z = 1 + z * (1 + z/2 * (1 + z/3 * (1 + z/4 * (1 + z/5 *
      (1 + z/6 * (1 + z/7 * (1 + z/8 * (1 + z/9 * (1 + z/10 * (1 + z/11)))))))))) := by
  norm_num [partialExp,Finset.sum_range_succ,Nat.factorial]
  ring

theorem atA : ‖exp a - (a-c)‖ ≤ 0.001 := by
  apply eval_error (boundA.trans (by norm_num))
  rw [horner]
  have hz : a = (⟨(299/1000),(2807/2000)⟩ : ℂ) := by
    apply Complex.ext <;> norm_num [a,b,q,o,pow_two,Complex.mul_re,Complex.mul_im]
  have h11 : 1 + a/11 = (⟨(11299/11000),(2807/22000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h10 : 1 + a/10 * (⟨(11299/11000),(2807/22000)⟩ : ℂ) = (⟨(89126871/88000000),(16277793/110000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h9 : 1 + a/9 * (⟨(89126871/88000000),(16277793/110000000)⟩ : ℂ) = (⟨(444651238027/440000000000),(39085821677/240000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h8 : 1 + a/8 * (⟨(444651238027/440000000000),(39085821677/240000000000)⟩ : ℂ) = (⟨(42628555726120147/42240000000000000),(193648067146051/1056000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h7 : 1 + a/7 * (⟨(42628555726120147/42240000000000000),(193648067146051/1056000000000000)⟩ : ℂ) = (⟨(42507790810361517259/42240000000000000000),(5918591318540609169/28160000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h6 : 1 + a/6 * (⟨(42507790810361517259/42240000000000000000),(5918591318540609169/28160000000000000000)⟩ : ℂ) = (⟨(202951772063152380965923/202752000000000000000000),(5664924782609804789573/23040000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h5 : 1 + a/5 * (⟨(202951772063152380965923/202752000000000000000000),(5664924782609804789573/23040000000000000000000)⟩ : ℂ) = (⟨(1674127044736375641522921281/1689600000000000000000000000),(2997483621786372850479974081/10137600000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h4 : 1 + a/4 * (⟨(1674127044736375641522921281/1689600000000000000000000000),(2997483621786372850479974081/10137600000000000000000000000)⟩ : ℂ) = (⟨(78693631310159767210486954310861/81100800000000000000000000000000),(187425893082989309494475404469/506880000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h3 : 1 + a/3 * (⟨(78693631310159767210486954310861/81100800000000000000000000000000),(187425893082989309494475404469/506880000000000000000000000000)⟩ : ℂ) = (⟨(224743437211021691055856202511388799/243302400000000000000000000000000000),(7237149470842390414917220831823659/14745600000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h2 : 1 + a/2 * (⟨(224743437211021691055856202511388799/243302400000000000000000000000000000),(7237149470842390414917220831823659/14745600000000000000000000000000000)⟩ : ℂ) = (⟨(61793118330831219039144277413238545871/77856768000000000000000000000000000000),(351131891040069876508888289198536201073/486604800000000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h1 : 1 + a * (⟨(61793118330831219039144277413238545871/77856768000000000000000000000000000000),(351131891040069876508888289198536201073/486604800000000000000000000000000000000)⟩ : ℂ) = (⟨(48563147024890119510744957567041766395767/216268800000000000000000000000000000000000),(5176239562233927940681210455236913549464041/3892838400000000000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, norm_def, Real.sqrt_le_iff]
  norm_num [a,b,c,normSq_apply]

theorem atB : ‖exp b - (-b-c)‖ ≤ 0.001 := by
  apply eval_error (boundB.trans (by norm_num))
  rw [horner]
  have hz : b = (⟨(-6147/10000),(-479/10000)⟩ : ℂ) := by
    apply Complex.ext <;> norm_num [a,b,q,o,pow_two,Complex.mul_re,Complex.mul_im]
  have h11 : 1 + b/11 = (⟨(103853/110000),(-479/110000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h10 : 1 + b/10 * (⟨(103853/110000),(-479/110000)⟩ : ℂ) = (⟨(1295173271/1375000000),(-23400587/5500000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h9 : 1 + b/9 * (⟨(1295173271/1375000000),(-23400587/5500000000)⟩ : ℂ) = (⟨(463143070731479/495000000000000),(-2337708578947/495000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h8 : 1 + b/8 * (⟨(463143070731479/495000000000000),(-2337708578947/495000000000000)⟩ : ℂ) = (⟨(18375969890902141487/19800000000000000000),(-3241806816337363/618750000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h7 : 1 + b/7 * (⟨(18375969890902141487/19800000000000000000),(-3241806816337363/618750000000000000)⟩ : ℂ) = (⟨(1272993222665743717179347/1386000000000000000000000),(-8164413209741301120721/1386000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h6 : 1 + b/6 * (⟨(1272993222665743717179347/1386000000000000000000000),(-8164413209741301120721/1386000000000000000000000)⟩ : ℂ) = (⟨(856034089844843264627974189/945000000000000000000000000),(-39969793261186533038559659/5940000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h5 : 1 + b/5 * (⟨(856034089844843264627974189/945000000000000000000000000),(-39969793261186533038559659/5940000000000000000000000000)⟩ : ℂ) = (⟨(1847336153071040173457322786512921/2079000000000000000000000000000000),(-16321914243334321315183000440253/2079000000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h4 : 1 + b/4 * (⟨(1847336153071040173457322786512921/2079000000000000000000000000000000),(-16321914243334321315183000440253/2079000000000000000000000000000000)⟩ : ℂ) = (⟨(35898303235074879456923932087047096713/41580000000000000000000000000000000000),(-49033950654203260622601731939590873/5197500000000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h3 : 1 + b/3 * (⟨(35898303235074879456923932087047096713/41580000000000000000000000000000000000),(-49033950654203260622601731939590873/5197500000000000000000000000000000000)⟩ : ℂ) = (⟨(1026545231915087809083582779624128984279853/1247400000000000000000000000000000000000000),(-14783993692229767715489500699834238554879/1247400000000000000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h2 : 1 + b/2 * (⟨(1026545231915087809083582779624128984279853/1247400000000000000000000000000000000000000),(-14783993692229767715489500699834238554879/1247400000000000000000000000000000000000000)⟩ : ℂ) = (⟨(332691873686417449621919592550272473810070653/445500000000000000000000000000000000000000000),(-200418978430595339201961095319038359536604187/12474000000000000000000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h1 : 1 + b * (⟨(332691873686417449621919592550272473810070653/445500000000000000000000000000000000000000000),(-200418978430595339201961095319038359536604187/12474000000000000000000000000000000000000000000)⟩ : ℂ) = (⟨(67382404777920319073395948043959483523487846082679/124740000000000000000000000000000000000000000000000),(-3230087949469361284254730722358125622669161660547/124740000000000000000000000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, norm_def, Real.sqrt_le_iff]
  norm_num [a,b,c,normSq_apply]

theorem atQ : ‖exp (q o) - c‖ ≤ 0.001 := by
  apply eval_error boundQ
  rw [horner]
  have hz : (q o) = (⟨(-225597293/100000000),(39020237/50000000)⟩ : ℂ) := by
    apply Complex.ext <;> norm_num [a,b,q,o,pow_two,Complex.mul_re,Complex.mul_im]
  have h11 : 1 + (q o)/11 = (⟨(874402707/1100000000),(39020237/550000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h10 : 1 + (q o)/10 * (⟨(874402707/1100000000),(39020237/550000000)⟩ : ℂ) = (⟨(896646800726783173/1100000000000000000),(12658270510581559/275000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h9 : 1 + (q o)/9 * (⟨(896646800726783173/1100000000000000000),(12658270510581559/275000000000000000)⟩ : ℂ) = (⟨(261255826418754418684391149/330000000000000000000000000),(29276027547152996525832427/495000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h8 : 1 + (q o)/8 * (⟨(261255826418754418684391149/330000000000000000000000000),(29276027547152996525832427/495000000000000000000000000)⟩ : ℂ) = (⟨(610614748205119601740245574602020233/792000000000000000000000000000000000),(5994550057260207528130078100306707/99000000000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h7 : 1 + (q o)/7 * (⟨(610614748205119601740245574602020233/792000000000000000000000000000000000),(5994550057260207528130078100306707/99000000000000000000000000000000000)⟩ : ℂ) = (⟨(412904425515965899211493392185715043426697787/554400000000000000000000000000000000000000000),(2046323903108388912599169652660100877186513/30800000000000000000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h6 : 1 + (q o)/6 * (⟨(412904425515965899211493392185715043426697787/554400000000000000000000000000000000000000000),(2046323903108388912599169652660100877186513/30800000000000000000000000000000000000000000)⟩ : ℂ) = (⟨(21510486342133455223954158940446832684852492057001863/30240000000000000000000000000000000000000000000000000),(5978411171849907626344154438914863972986607337965869/83160000000000000000000000000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h5 : 1 + (q o)/5 * (⟨(21510486342133455223954158940446832684852492057001863/30240000000000000000000000000000000000000000000000000),(5978411171849907626344154438914863972986607337965869/83160000000000000000000000000000000000000000000000000)⟩ : ℂ) = (⟨(37024661814880392744022370686069809858072440144924406557782309/55440000000000000000000000000000000000000000000000000000000000),(933622895998260238219539927617813275763884081393579985018801/11880000000000000000000000000000000000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h4 : 1 + (q o)/4 * (⟨(37024661814880392744022370686069809858072440144924406557782309/55440000000000000000000000000000000000000000000000000000000000),(933622895998260238219539927617813275763884081393579985018801/11880000000000000000000000000000000000000000000000000000000000)⟩ : ℂ) = (⟨(40449964334194151784191052357155216516604942755099444696569667213607953/66528000000000000000000000000000000000000000000000000000000000000000000),(357471706305531607176432035098115930309775705171563860939063157102731/4158000000000000000000000000000000000000000000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h3 : 1 + (q o)/3 * (⟨(40449964334194151784191052357155216516604942755099444696569667213607953/66528000000000000000000000000000000000000000000000000000000000000000000),(357471706305531607176432035098115930309775705171563860939063157102731/4158000000000000000000000000000000000000000000000000000000000000000000)⟩ : ℂ) = (⟨(10386641361832492413918889471039048313691821558185233810187403508359455536976867/19958400000000000000000000000000000000000000000000000000000000000000000000000000),(311070000276283771531189397374225882679914299161482009930897604032944419695799/3326400000000000000000000000000000000000000000000000000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h2 : 1 + (q o)/2 * (⟨(10386641361832492413918889471039048313691821558185233810187403508359455536976867/19958400000000000000000000000000000000000000000000000000000000000000000000000000),(311070000276283771531189397374225882679914299161482009930897604032944419695799/3326400000000000000000000000000000000000000000000000000000000000000000000000000)⟩ : ℂ) = (⟨(1502825523796308293044052655638235143530456807118730108264766208230232195131866862566613/3991680000000000000000000000000000000000000000000000000000000000000000000000000000000000),(97379778792594997710008393291484150072666234036814789624048324860381502267657600120579/997920000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  have h1 : 1 + (q o) * (⟨(1502825523796308293044052655638235143530456807118730108264766208230232195131866862566613/3991680000000000000000000000000000000000000000000000000000000000000000000000000000000000),(97379778792594997710008393291484150072666234036814789624048324860381502267657600120579/997920000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩ : ℂ) = (⟨(472005930163313023024430363694755418752864315372690784888694664465788428342900981525703266089/6336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(14703379131084609462206200995806953144688929949616378200427256615361671101361859153637475561987/199584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩ : ℂ) := by
    rw [hz]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,normSq_apply]
  rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, norm_def, Real.sqrt_le_iff]
  norm_num [a,b,c,normSq_apply]

end EAC.MM.Local

end


/- Contraction -/

noncomputable section
namespace EAC.MM.Local
open Complex
set_option maxHeartbeats 700000

theorem expA : ‖exp a‖ ≤ 1.4 := by
  have h : ‖a-c‖ ≤ 1.39 := by
    rw [norm_def,Real.sqrt_le_iff]; norm_num [a,c,normSq_apply]
  linarith [norm_le_norm_sub_add (exp a) (a-c),atA]
theorem expB : ‖exp b‖ ≤ 1.4 := by
  have h : ‖-b-c‖ ≤ 1.39 := by
    rw [norm_def,Real.sqrt_le_iff]; norm_num [b,c,normSq_apply]
  linarith [norm_le_norm_sub_add (exp b) (-b-c),atB]
theorem expQ : ‖exp (q o)‖ ≤ 0.11 := by
  have h : ‖c‖ ≤ 0.109 := by
    rw [norm_def,Real.sqrt_le_iff]; norm_num [c,normSq_apply]
  linarith [norm_le_norm_sub_add (exp (q o)) c,atQ]

private theorem denom {z v d : ℂ} (h : ‖z-v‖ ≤ 0.001) (hv : 1.1 ≤ ‖v+d‖) :
    1 ≤ ‖z+d‖ := by
  have ht := norm_le_norm_sub_add (v+d) (z+d)
  rw [add_sub_add_right_eq_sub, norm_sub_rev v] at ht
  linarith
theorem denomA : 1 ≤ ‖exp a + -1‖ := by
  apply denom atA
  rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), Complex.sq_norm]
  norm_num [a,c,normSq_apply]
theorem denomB : 1 ≤ ‖exp b + 1‖ := by
  apply denom atB
  rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), Complex.sq_norm]
  norm_num [b,c,normSq_apply]


/-- Two-point exponential remainder, relative to one fixed linearization. -/
-- analytic estimates follow
theorem remainder {z u v : ℂ} {r : ℝ} (hr : r ≤ 0.05)
    (hu : ‖u-z‖ ≤ r) (hv : ‖v-z‖ ≤ r) :
    ‖exp u - exp v - exp z * (u-v)‖ ≤ ‖exp z‖ * (5*r) * ‖u-v‖ := by
  have hn := norm_nonneg (u-v)
  have hn' := norm_nonneg (v-z)
  have hd : ‖u-v‖ ≤ 2*r := by
    have hh := norm_sub_le_of_le hu hv
    rw [sub_sub_sub_cancel_right] at hh
    linarith
  have h1 := Complex.norm_exp_sub_one_le (show ‖v-z‖ ≤ 1 by linarith)
  have h2 := Complex.norm_exp_sub_one_sub_id_le (show ‖u-v‖ ≤ 1 by linarith)
  have h3 := norm_le_norm_sub_add (exp (v-z)) 1
  rw [norm_one] at h3
  have h4 : ‖exp (v-z)‖ ≤ 1.1 := by linarith
  have h5 : ‖exp (v-z) - 1‖ ≤ 2*r := by linarith
  have id' : exp u - exp v - exp z * (u-v) =
      exp z * (exp (v-z) * (exp (u-v) - 1 - (u-v)) + (exp (v-z) - 1)*(u-v)) := by
    have hu' : exp z * exp (v-z) * exp (u-v) = exp u := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have hv' : exp z * exp (v-z) = exp v := by rw [← exp_add, add_sub_cancel]
    linear_combination -hu' + hv'
  rw [id', norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  have e1 := mul_le_mul h4 h2 (norm_nonneg _) (by norm_num)
  have e2 := mul_le_mul_of_nonneg_right h5 hn
  nlinarith [mul_le_mul_of_nonneg_right hd hn, mul_nonneg (hn'.trans hv) hn]

def ball := Metric.closedBall o (0.01 : ℝ)
theorem center : o ∈ ball := Metric.mem_closedBall_self (by norm_num)
theorem near {p : ℂ × ℂ} (h : p ∈ ball) : ‖p.1-a‖ ≤ 0.01 ∧ ‖p.2-b‖ ≤ 0.01 := by
  rw [ball, Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm] at h
  exact h

theorem q_lip {p s : ℂ × ℂ} (hp : p ∈ ball) (hs : s ∈ ball) :
    ‖q p - q s‖ ≤ 4.5 * dist p s := by
  have h1 : ‖p.1+s.1‖ ≤ 3 := by
    linarith [norm_add_le p.1 s.1, norm_le_norm_sub_add p.1 a, norm_le_norm_sub_add s.1 a,
      boundA,(near hp).1,(near hs).1]
  have h2 : ‖p.2+s.2‖ ≤ 1.5 := by
    linarith [norm_add_le p.2 s.2, norm_le_norm_sub_add p.2 b, norm_le_norm_sub_add s.2 b,
      boundB,(near hp).2,(near hs).2]
  have h3 : ‖p.1-s.1‖ ≤ dist p s := by rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_left _ _
  have h4 : ‖p.2-s.2‖ ≤ dist p s := by rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _
  rw [show q p - q s = (p.1+s.1)*(p.1-s.1) - (p.2+s.2)*(p.2-s.2) by unfold q; ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  linarith [mul_le_mul h1 h3 (norm_nonneg _) (by norm_num),
    mul_le_mul h2 h4 (norm_nonneg _) (by norm_num)]

theorem q_near {p : ℂ × ℂ} (hp : p ∈ ball) : ‖q p - q o‖ ≤ 0.05 := by
  linarith [q_lip hp center, show dist p o ≤ 0.01 from hp]

theorem perturb {p s : ℂ × ℂ} (hp : p ∈ ball) (hs : s ∈ ball) :
    ‖exp (q p) - exp (q s)‖ ≤ 0.65 * dist p s := by
  have h := remainder (by norm_num) (q_near hp) (q_near hs)
  have hh := norm_le_norm_sub_add (exp (q p)-exp (q s)) (exp (q o)*(q p-q s))
  rw [norm_mul] at hh
  have e := mul_le_mul expQ (q_lip hp hs) (norm_nonneg _) (by norm_num)
  linarith [dist_nonneg (x := p) (y := s)]

def step (z e x t : ℂ) := x - (exp x + t + e*x)/(exp z + e)
def T (p : ℂ × ℂ) : ℂ × ℂ :=
  (step a (-1) p.1 (exp (q p)), step b 1 p.2 (exp (q p)))

theorem divide {x d : ℂ} (hd : 1 ≤ ‖d‖) : ‖x / d‖ ≤ ‖x‖ := by
  rw [norm_div]
  exact div_le_self (norm_nonneg _) hd

theorem step_lip {z e x y t u : ℂ} {d : ℝ}
    (hd : 1 ≤ ‖exp z + e‖) (he : ‖exp z‖ ≤ 1.4)
    (hx : ‖x-z‖ ≤ 0.01) (hy : ‖y-z‖ ≤ 0.01)
    (hxy : ‖x-y‖ ≤ d) (htu : ‖t-u‖ ≤ 0.65*d) :
    ‖step z e x t - step z e y u‖ ≤ 0.75*d := by
  have hn : exp z + e ≠ 0 := by intro h; rw [h,norm_zero] at hd; norm_num at hd
  have hid : step z e x t - step z e y u =
      -((exp x - exp y - exp z*(x-y)) + (t-u))/(exp z + e) := by
    unfold step
    field_simp
    ring
  rw [hid]
  apply (divide hd).trans
  rw [norm_neg]
  apply (norm_add_le _ _).trans
  have hh := remainder (by norm_num) hx hy
  linarith [mul_le_mul he hxy (norm_nonneg _) (by norm_num), (norm_nonneg _).trans hxy]

theorem contracts {p s : ℂ × ℂ} (hp : p ∈ ball) (hs : s ∈ ball) :
    dist (T p) (T s) ≤ 0.75 * dist p s := by
  rw [Prod.dist_eq, max_le_iff, dist_eq_norm (T p).1 (T s).1, dist_eq_norm (T p).2 (T s).2]
  constructor
  · exact step_lip denomA expA (near hp).1 (near hs).1
      (by rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_left _ _) (perturb hp hs)
  · exact step_lip denomB expB (near hp).2 (near hs).2
      (by rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _) (perturb hp hs)
end EAC.MM.Local

end


/- Existence -/

noncomputable section
namespace EAC.MM.Local
open Complex

theorem move_center : dist (T o) o ≤ 0.002 := by
  have h1 : ‖exp a + exp (q o) + -1*a‖ ≤ 0.002 := by
    rw [show exp a + exp (q o) + -1*a = (exp a - (a-c)) + (exp (q o)-c) by ring]
    exact (norm_add_le_of_le atA atQ).trans (by norm_num)
  have h2 : ‖exp b + exp (q o) + 1*b‖ ≤ 0.002 := by
    rw [show exp b + exp (q o) + 1*b = (exp b - (-b-c)) + (exp (q o)-c) by ring]
    exact (norm_add_le_of_le atB atQ).trans (by norm_num)
  rw [Prod.dist_eq,max_le_iff,dist_eq_norm,dist_eq_norm]
  change ‖step a (-1) a (exp (q o)) - a‖ ≤ _ ∧ ‖step b 1 b (exp (q o)) - b‖ ≤ _
  simp only [step, sub_right_comm _ _ a, sub_right_comm _ _ b, sub_self, zero_sub, norm_neg]
  exact ⟨(divide denomA).trans h1, (divide denomB).trans h2⟩

theorem maps {p : ℂ × ℂ} (hp : p ∈ ball) : T p ∈ ball := by
  change dist (T p) o ≤ 0.01
  linarith [dist_triangle (T p) (T o) o, contracts hp center, move_center,
    show dist p o ≤ 0.01 from hp]

theorem fixed : ∃ p ∈ ball, T p = p := by
  have ht : Continuous T := by
    unfold T step q
    fun_prop
  have hc : IsCompact ball := isCompact_closedBall _ _
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn ⟨o,center⟩ (ht.dist continuous_id).continuousOn
  refine ⟨p,hp,dist_eq_zero.mp ?_⟩
  have he : dist (T p) p ≤ dist (T (T p)) (T p) := hmin (maps hp)
  linarith [contracts (maps hp) hp, dist_nonneg (x := T p) (y := p)]

theorem step_eq {z e x t : ℂ} (hd : 1 ≤ ‖exp z + e‖) (h : step z e x t = x) :
    exp x + t + e*x = 0 := by
  have hn : exp z + e ≠ 0 := by intro he; rw [he,norm_zero] at hd; norm_num at hd
  exact (div_eq_zero_iff.mp (sub_eq_self.mp h)).resolve_right hn

theorem fixed_iff (p : ℂ × ℂ) : T p = p ↔ Equations p.1 p.2 := by
  constructor
  · intro hp
    have h1 := step_eq denomA (show step a (-1) p.1 (exp (q p)) = p.1 from congrArg Prod.fst hp)
    have h2 := step_eq denomB (show step b 1 p.2 (exp (q p)) = p.2 from congrArg Prod.snd hp)
    change exp p.1 + exp (q p) = p.1 ∧ exp p.2 + exp (q p) = -p.2
    constructor
    · linear_combination h1
    · linear_combination h2
  · rintro ⟨h₁,h₂⟩
    apply Prod.ext <;> simp [T,step,q,h₁,h₂]

end EAC.MM.Local

namespace EAC.MM
open Local

/-- An actual root of the system on p. 7 of Mantova–Masser, and local uniqueness. -/
theorem unique_in_box :
    ∃! p : ℂ × ℂ, dist p o ≤ 0.01 ∧ Equations p.1 p.2 := by
  obtain ⟨x,hx,hT⟩ := fixed
  refine ⟨x, ⟨hx, (fixed_iff x).mp hT⟩, ?_⟩
  rintro y ⟨hy,he⟩
  have h := contracts (show y ∈ ball from hy) hx
  rw [(fixed_iff y).mpr he, hT] at h
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x := y) (y := x)])

theorem solution :
    ∃ z w : ℂ, Complex.exp z + Complex.exp (z^2-w^2) = z ∧
      Complex.exp w + Complex.exp (z^2-w^2) = -w := by
  obtain ⟨p,⟨_,he⟩,_⟩ := unique_in_box
  exact ⟨p.1,p.2,he⟩

theorem incidence_point : ∃ x, graph x ∈ V := by
  obtain ⟨z,w,he⟩ := solution
  exact ⟨X z w,(exponential_pair _).mpr ⟨rfl,he⟩⟩
end EAC.MM

end
end
