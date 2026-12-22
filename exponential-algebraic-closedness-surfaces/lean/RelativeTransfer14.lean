module
public import RelativeJoin14

@[expose] public section
noncomputable section
open Set MvPolynomial
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
variable {K : Type} [Field K] [Algebra ℂ K] {n r k : ℕ}

/-- A common polynomial numerator and denominator at the generic and all
    complex torus points. These witnesses let proper opens pass through integer
    character substitutions with negative exponents. -/
def PairRegular (z : Coord r → K) (f : Point r → ℂ) (v : K) : Prop :=
  ∃ N D : MvPolynomial (Coord r) ℂ, (aeval z D ≠ 0 ∧ v*aeval z D = aeval z N) ∧
    ∀ p : Point r, Torus p.2 → eval (coords p) D ≠ 0 ∧ f p * eval (coords p) D = eval (coords p) N

theorem PairRegular.polynomial (z : Coord r → K) (P : MvPolynomial (Coord r) ℂ) :
    PairRegular z (fun p => eval (coords p) P) (aeval z P) :=
  ⟨P,1,by simp,fun _ _ => by simp⟩
theorem PairRegular.c (z : Coord r → K) (v : ℂ) :
    PairRegular z (fun _ => v) (algebraMap ℂ K v) := by
  simpa using PairRegular.polynomial z (C v)
theorem PairRegular.var (z : Coord r → K) (i : Coord r) :
    PairRegular z (fun p => coords p i) (z i) := by
  simpa using PairRegular.polynomial z (X i)

variable {z : Coord r → K} {f g : Point r → ℂ} {c t : K}

theorem PairRegular.add (hf : PairRegular z f c) (hg : PairRegular z g t) :
    PairRegular z (fun p => f p + g p) (c+t) := by
  obtain ⟨P,D,⟨hd,he⟩,hp⟩ := hf
  obtain ⟨Q,E,⟨hE,he'⟩,hq⟩ := hg
  have bridge {L : Type} [Field L] (c t d e p q : L) (h : c*d=p) (h' : t*e=q) :
      (c+t)*(d*e) = p*e+q*d := by rw [← h,← h']; ring
  refine ⟨P*E+Q*D,D*E,?_,?_⟩
  · simp only [map_mul,map_add]
    exact ⟨mul_ne_zero hd hE,bridge _ _ _ _ _ _ he he'⟩
  intro p ht
  obtain ⟨hn,ha⟩ := hp p ht
  obtain ⟨hm,hb⟩ := hq p ht
  simp only [map_mul,map_add]
  exact ⟨mul_ne_zero hn hm,bridge _ _ _ _ _ _ ha hb⟩

theorem PairRegular.mul (hf : PairRegular z f c) (hg : PairRegular z g t) :
    PairRegular z (fun p => f p * g p) (c*t) := by
  obtain ⟨P,D,⟨hd,he⟩,hp⟩ := hf
  obtain ⟨Q,E,⟨hE,he'⟩,hq⟩ := hg
  refine ⟨P*Q,D*E,?_,?_⟩
  · simp only [map_mul]
    exact ⟨mul_ne_zero hd hE,by rw [← he,← he']; ring⟩
  intro p ht
  obtain ⟨hn,ha⟩ := hp p ht
  obtain ⟨hm,hb⟩ := hq p ht
  simp only [map_mul]
  exact ⟨mul_ne_zero hn hm,by rw [← ha,← hb]; ring⟩

theorem PairRegular.inv (hf : PairRegular z f c) (hn : c ≠ 0)
    (hp : ∀ p, Torus p.2 → f p ≠ 0) : PairRegular z (fun p => (f p)⁻¹) c⁻¹ := by
  obtain ⟨N,D,⟨hd,he⟩,hv⟩ := hf
  refine ⟨D,N,?_,fun p ht => ?_⟩
  · rw [← he]; exact ⟨mul_ne_zero hn hd,by rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]⟩
  obtain ⟨hpD,he'⟩ := hv p ht
  rw [← he']
  exact ⟨mul_ne_zero (hp p ht) hpD,by rw [← mul_assoc,inv_mul_cancel₀ (hp p ht),one_mul]⟩

theorem PairRegular.pow (hf : PairRegular z f c) (m : ℕ) :
    PairRegular z (fun p => (f p)^m) (c^m) := by
  induction m with
  | zero => simpa using PairRegular.c z 1
  | succ m hm => simpa [pow_succ] using hm.mul hf

theorem PairRegular.zpow (hf : PairRegular z f c) (hn : c ≠ 0)
    (hp : ∀ p, Torus p.2 → f p ≠ 0) (m : ℤ) :
    PairRegular z (fun p => (f p)^m) (c^m) := by
  cases m with
  | ofNat m => simpa using hf.pow m
  | negSucc m => simpa [zpow_negSucc] using (hf.inv hn hp).pow (m+1)

theorem PairRegular.fsum {ι : Type} (s : Finset ι) (v : ι → K) (h : ι → Point r → ℂ)
    (hh : ∀ i ∈ s, PairRegular z (h i) (v i)) :
    PairRegular z (fun p => ∑ i ∈ s, h i p) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simpa using PairRegular.c z 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hh i (Finset.mem_insert_self ..)).add (ih fun j hj => hh j (Finset.mem_insert_of_mem hj))

theorem PairRegular.fprod {ι : Type} (s : Finset ι) (v : ι → K) (h : ι → Point r → ℂ)
    (hh : ∀ i ∈ s, PairRegular z (h i) (v i)) :
    PairRegular z (fun p => ∏ i ∈ s, h i p) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simpa using PairRegular.c z 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hh i (Finset.mem_insert_self ..)).mul (ih fun j hj => hh j (Finset.mem_insert_of_mem hj))

theorem PairRegular.zero_iff (hy : ∀ i, z (.inr i) ≠ 0) (hf : PairRegular z f c) :
    c = 0 ↔ ∀ p ∈ pointLocus z, f p = 0 := by
  obtain ⟨N,D,⟨hd,he⟩,hv⟩ := hf
  constructor
  · intro hc p hp
    obtain ⟨_,eq⟩ := hv p hp.1
    have hn : aeval z N = 0 := by rw [← he,hc,zero_mul]
    exact (mul_eq_zero.mp (eq.trans ((pointLocus_zero hy N).mp hn p hp))).resolve_right (hv p hp.1).1
  intro h
  have hn := (pointLocus_zero hy N).mpr (fun p hp => by rw [← (hv p hp.1).2,h p hp,zero_mul])
  exact (mul_eq_zero.mp (he.trans hn)).resolve_right hd

def fieldRestore (D : Rows n r) (b : Vec n) (z : Coord r → K) : Coord n → K :=
  Sum.elim (fun i => algebraMap ℂ K (b i) + ∑ j, (D i j : K)*z (.inl j))
    (fun i => algebraMap ℂ K (Complex.exp (b i)) * ∏ j, (z (.inr j))^(D i j))

theorem restore_regular_pair (D : Rows n r) (b : Vec n) (hy : ∀ i, z (.inr i) ≠ 0)
    (i : Coord n) :
    PairRegular z (fun p => coords (restore D b p) i) (fieldRestore D b z i) := by
  cases i with
  | inl i =>
    apply (PairRegular.c z (b i)).add
    apply PairRegular.fsum
    intro j _
    have h := (PairRegular.c z (D i j : ℂ)).mul (PairRegular.var z (.inl j))
    simpa [coords] using h
  | inr i =>
    apply (PairRegular.c z (Complex.exp (b i))).mul
    apply PairRegular.fprod
    intro j _
    exact (PairRegular.var z (.inr j)).zpow (hy j) (fun p hp => hp j) _

theorem restore_polynomial_pair (D : Rows n r) (b : Vec n) (hy : ∀ i, z (.inr i) ≠ 0)
    (P : MvPolynomial (Coord n) ℂ) :
    PairRegular z (fun p => eval (coords (restore D b p)) P) (aeval (fieldRestore D b z) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using PairRegular.c z c
  | add a b ha hb => simpa only [map_add] using ha.add hb
  | mul_X a i ha => simpa only [map_mul,aeval_X,eval_X] using ha.mul (restore_regular_pair D b hy i)

/-- Recover the principal open required by the literal restoration target
    from generic vanishing of the fiber ideal and nonvanishing of the actual
    requested polynomial at the restored generic point. -/
theorem restored_principal {V : Set (Point n)} (hc : ClosedG V) (A : Rows k n)
    (u : Vec k) (D : Rows n r) (b : Vec n) (hy : ∀ i, z (.inr i) ≠ 0)
    (P : MvPolynomial (Coord n) ℂ)
    (good : ∀ Q : MvPolynomial (Coord n) ℂ,
      (∀ p ∈ above V A (graph u), eval (coords p) Q = 0) → aeval (fieldRestore D b z) Q = 0)
    (hne : aeval (fieldRestore D b z) P ≠ 0) :
    ∃ g, Principal (pointLocus z) (fun p => restore D b p ∈ above V A (graph u) ∧
      eval (coords (restore D b p)) P ≠ 0) g := by
  have inside (p) (hp : p ∈ pointLocus z) : restore D b p ∈ above V A (graph u) := by
    apply (above_closed hc A (graph u)).2 _
      (fun j => mul_ne_zero (expo_torus _ _) (mon_torus D hp.1 _))
    intro f hf h
    obtain ⟨Q,hQ⟩ := as_polynomial hf
    simp_rw [hQ] at h ⊢
    exact ((restore_polynomial_pair D b hy Q).zero_iff hy).mp (good Q h) p hp
  obtain ⟨N,E,⟨hden,he⟩,hp⟩ := restore_polynomial_pair D b hy P
  have non : aeval z N ≠ 0 := by
    rw [← he]
    exact mul_ne_zero hne hden
  refine ⟨_,poly_eval N,?_,fun p hmem hn => ⟨inside p hmem,?_⟩⟩
  · by_contra! he
    exact non ((pointLocus_zero hy N).mpr he)
  exact left_ne_zero_of_mul ((hp p hmem.1).2 ▸ hn)

end EAC.ResultI.Count.HP.Path.Relative
end
