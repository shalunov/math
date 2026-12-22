module
public import Products9
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo

private abbrev dep (x : Space 2) : Space 1 := fun _ => x 0
private abbrev ix (k : ℕ) : Index 1 := fun _ => k

/-- The rectangular mixed derivative array of a ruled strip. After one vertical
    derivative it is the difference of the endpoints; after two it vanishes. -/
private def ruledData (D E : Data 1) (a : Index 2) (x : Space 2) : ℝ :=
  if a 1 = 0 then (1-x 1) * D (ix (a 0)) (dep x) + x 1 * E (ix (a 0)) (dep x)
  else if a 1 = 1 then E (ix (a 0)) (dep x) - D (ix (a 0)) (dep x)
  else 0

private theorem secantDerivAt {r k : ℕ} {D : Data 1} (h : Coherent r D) (hk : k < r)
    (i : Fin 2) {x y : Space 2} (hx : cube x) (hy : cube y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => D (ix k) (fun _ => mix x y s i))
      ((y i - x i) * D (ix (k+1)) (fun _ => mix x y t i)) t := by
  have eqb : bump (ix k) 0 = ix (k+1) := by
    funext j
    rw [Subsingleton.elim j 0]
    simp [bump,ix]
  have em (s : ℝ) : mix (fun _ : Fin 1 => x i) (fun _ => y i) s =
      (fun _ : Fin 1 => mix x y s i) := by funext j; rfl
  simpa only [Fin.sum_univ_one,eqb,em] using
    h (ix k) (fun _ => hk) (fun _ => x i) (fun _ => y i)
      (fun _ => hx i) (fun _ => hy i) t ht

private theorem ruled_coherent {r : ℕ} {D E : Data 1} (hd : Coherent r D) (he : Coherent r E) :
    Coherent r (ruledData D E) := by
  intro a ha x y hx hy t ht
  have H := secantDerivAt hd (ha 0) 0 hx hy ht
  have J := secantDerivAt he (ha 0) 0 hx hy ht
  have Y : HasDerivAt (fun s => mix x y s 1) (y 1 - x 1) t := by
    simpa only [mix,one_mul] using (((hasDerivAt_id' t).mul_const (y 1 - x 1)).const_add (x 1))
  by_cases h0 : a 1 = 0
  · have K := (((hasDerivAt_const t (1:ℝ)).sub Y).mul H).add (Y.mul J)
    simp only [Pi.sub_apply] at K
    simp [ruledData,Fin.sum_univ_two,bump,h0]
    convert K using 1
    ring
  by_cases h1 : a 1 = 1
  · have K := J.sub H
    simp [ruledData,Fin.sum_univ_two,bump,h1]
    convert K using 1
    ring
  · have h2 : a 1 + 1 ≠ 1 := by omega
    simpa [ruledData,Fin.sum_univ_two,bump,h0,h1,h2] using
      (hasDerivAt_const t (0:ℝ))

private theorem affine_abs {z l u C : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    (hl : |l| ≤ C) (hu : |u| ≤ C) : |(1-z)*l+z*u| ≤ C := by
  calc
    _ ≤ |(1-z)*l| + |z*u| := abs_add_le _ _
    _ = (1-z)*|l| + z*|u| := by rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hz.2),abs_of_nonneg hz.1]
    _ ≤ (1-z)*C + z*C := add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hz.2))
      (mul_le_mul_of_nonneg_left hu hz.1)
    _ = C := by ring

/-- Uniform rectangular derivative control on the complete two-parameter
    interpolation of two synchronized univariate charts. -/
theorem band_jet {r B : ℕ} {a b : Space 1 → ℝ}
    (ha : JetBound r B a) (hb : JetBound r B b) :
    JetBound r (2*B) (fun u : Space 2 =>
      (1 - u 1)*a (fun _ => u 0) + u 1*b (fun _ => u 0)) := by
  obtain ⟨hA,D,hd,eA,bd⟩ := ha
  obtain ⟨hB,E,he,eB,be⟩ := hb
  refine ⟨fun u hu => affine_abs ⟨(hu 1).1.le,(hu 1).2.le⟩
    (hA (dep u) (fun _ => hu 0)) (hB (dep u) (fun _ => hu 0)),
    ruledData D E, ruled_coherent hd he, ?_, ?_⟩
  · funext u
    change (1 - u 1)*D 0 (dep u) + u 1*E 0 (dep u) = _
    rw [eA,eB]
  intro m hm u hu
  have A := bd (ix (m 0)) (fun _ => hm 0) (dep u) (fun _ => hu 0)
  have C := be (ix (m 0)) (fun _ => hm 0) (dep u) (fun _ => hu 0)
  unfold ruledData
  split
  · apply (affine_abs ⟨(hu 1).1.le,(hu 1).2.le⟩ A C).trans
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) B]
  split
  · apply (abs_sub _ _).trans
    simpa [two_mul] using add_le_add C A
  · simp

/-- A univariate jet pulled back along the first coordinate has the same bound. -/
theorem pull0_jet {r B : ℕ} {f : Space 1 → ℝ} (h : JetBound r B f) :
    JetBound r B (fun u : Space 2 => f (fun _ => u 0)) := by
  obtain ⟨hf,D,hd,ef,bd⟩ := h
  refine ⟨fun u hu => hf (dep u) (fun _ => hu 0),ruledData D D,ruled_coherent hd hd,?_,?_⟩
  · funext u
    change (1-u 1)*D 0 (dep u) + u 1*D 0 (dep u) = _
    rw [ef]
    ring
  intro m hm u hu
  unfold ruledData
  split
  · have A := bd (ix (m 0)) (fun _ => hm 0) (dep u) (fun _ => hu 0)
    exact affine_abs ⟨(hu 1).1.le,(hu 1).2.le⟩ A A
  · split <;> simp

/-- Independent curve coordinates multiply without any binomial loss:
    the rectangular (j,k) derivative is exactly a single product. -/
theorem tensor_jet {r B C : ℕ} {f g : Space 1 → ℝ} (hf : JetBound r B f) (hg : JetBound r C g) :
    JetBound r (B*C) (fun u : Space 2 => f (fun _ => u 0) * g (fun _ => u 1)) := by
  obtain ⟨hf,D,hd,eD,bd⟩ := hf
  obtain ⟨hg,E,he,eE,be⟩ := hg
  let M : Data 2 := fun m u => D (ix (m 0)) (fun _ => u 0) * E (ix (m 1)) (fun _ => u 1)
  refine ⟨?_,M,?_,?_,?_⟩
  · intro u hu
    rw [abs_mul]
    simpa using mul_le_mul (hf (fun _ => u 0) (fun _ => hu 0))
      (hg (fun _ => u 1) (fun _ => hu 1)) (abs_nonneg _) zero_le_one
  · intro m hm x y hx hy t ht
    have K := (secantDerivAt hd (hm 0) 0 hx hy ht).mul (secantDerivAt he (hm 1) 1 hx hy ht)
    simp [M,Fin.sum_univ_two,bump]
    convert K using 1
    ring
  · funext u
    change D 0 (fun _ => u 0) * E 0 (fun _ => u 1) = _
    rw [eD,eE]
  intro m hm u hu
  unfold M
  rw [abs_mul,Nat.cast_mul]
  exact mul_le_mul (bd (ix (m 0)) (fun _ => hm 0) (fun _ => u 0) (fun _ => hu 0))
    (be (ix (m 1)) (fun _ => hm 1) (fun _ => u 1) (fun _ => hu 1)) (abs_nonneg _) (Nat.cast_nonneg _)

theorem pull1_jet {r B : ℕ} {f : Space 1 → ℝ} (h : JetBound r B f) :
    JetBound r B (fun u : Space 2 => f (fun _ => u 1)) := by
  simpa only [Nat.one_mul,one_mul] using tensor_jet (unit_jet 1 r) h

end EAC.ResultI.Count.HP.Geo
end
