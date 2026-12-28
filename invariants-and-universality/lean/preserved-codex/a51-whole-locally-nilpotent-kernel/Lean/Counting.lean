module

public import Sites

/-!
Counting occupied sites. On a single residue class the separated
sample estimate gives exponent 3h. The remaining factors depend on
the fixed systems and on the small stabilizer scale, independently
of the widths and the size of the chart.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set

variable {d h k s L : ℕ} {G : Type*} [Group G] {m : Scheme G d} {w : Width d}
    {f : Vec h → Vec d} {r : Table d} {z t : Vec d} {U : Set (Vec d)}

theorem atMostUnion {I X : Type*} {P : Set I} {W : I → Set X} {C M : ℕ}
    (p : AtMost P C) (u : ∀ i ∈ P, AtMost (W i) M) :
    AtMost (⋃ i ∈ P, W i) (C*M) := by
  refine ⟨p.1.biUnion (fun i h => (u i h).1),?_⟩
  have a := Ordered.countUnion (a := 1) (b := M) p.1 (f := W)
    (fun i h => (u i h).1) (fun i h => by rw [one_mul]; exact (u i h).2)
  rw [one_mul] at a
  exact a.trans (Nat.mul_le_mul_right _ p.2)

theorem atMostProd {I X : Type*} {P : Set I} {W : Set X} {C M : ℕ}
    (p : AtMost P C) (q : AtMost W M) : AtMost (P ×ˢ W) (C*M) :=
  ⟨p.1.prod q.1,by rw [ncard_prod]; exact Nat.mul_le_mul p.2 q.2⟩

def countFactor (d k : ℕ) := k*2*((d*36+2)*(4*(d+1)))+1

theorem sampleSize (d L : ℕ) : (2*L+1)^d < 2^((2*L+2)*(d+1)) := by
  rw [pow_mul]
  have p := power_two_bound (2*L+2)
  have q : 2*L+1 ≤ 2^(2*L+2) := by omega
  exact lt_of_le_of_lt (Nat.pow_le_pow_left q d) (pow_lt_pow_right₀ (by omega) (by omega))

theorem sampleDegree (d k h : ℕ) (p : 1 ≤ L) :
    (k*2*((d*(6*L)^2+2)*((2*L+2)*(d+1)))+1)^h ≤
    countFactor d k ^ h * L^(3*h) := by
  have a : 1 ≤ L^2 := Nat.one_le_pow 2 L p
  have b : 1 ≤ L^3 := Nat.one_le_pow 3 L p
  have r : d*(6*L)^2 + 2 ≤ (d*36+2)*L^2 := by nlinarith
  have u : (2*L+2)*(d+1) ≤ 4*(d+1)*L := by nlinarith
  rw [pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  refine (Nat.add_le_add (Nat.mul_le_mul_left (k*2) (Nat.mul_le_mul r u)) b).trans ?_
  unfold countFactor
  exact le_of_eq (by ring)

theorem intError {x y : ℤ} (p : (x-y).natAbs ≤ L) :
    |(x:ℚ) - (y:ℚ)| ≤ (L:ℚ) := by
  rw [← Int.cast_sub,ratAbs]
  exact Nat.cast_le.mpr p

theorem uniformSample {I : Type} [Fintype I] (v : I → Vec h) (u : I → Vec d)
    (p : Complexity v k u) (a : I → Vec d) (pw : ∀ i, 0 < w i)
    (small : Fintype.card I ≤ (2*L+1)^d) (pos : 1 ≤ L)
    (cube : ∀ i j, Near (L+L) (a i) (a j))
    (sep : ∀ i j, i ≠ j → ∃ t, 8 ≤ (a i t-a j t).natAbs)
    (link : ∀ i, Near 1 (site w (u i)) (a i)) :
    Fintype.card I ≤ countFactor d k ^ h * L^(3*h) := by
  let g (i : I) (t : Fin d) := (u i t : ℚ)/(w t : ℚ)
  have reg (t) : Degree v k (fun i => g i t) :=
    ((p t).scale (w t : ℚ)⁻¹).congr fun _ => by unfold g; rw [div_eq_mul_inv,mul_comm]
  have up (i t) : |g i t - (a i t : ℚ)| ≤ 2 := by
    have x := siteError (u := u i t) (pw t)
    have y := intError (link i t)
    simp only [site,Nat.cast_one] at y
    unfold g
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp x,abs_le.mp y])
  have dist (i j t) : |g i t - g j t| ≤ ((6*L:ℕ):ℚ) := by
    have r := abs_le.mp (intError (cube i j t))
    have l : (1:ℚ) ≤ L := by exact_mod_cast pos
    push_cast at r ⊢
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (up i t),abs_le.mp (up j t)])
  have low (i j) (ne : i ≠ j) : ∃ t, 1 ≤ |g i t - g j t| := by
    obtain ⟨t,b⟩ := sep i j ne
    have a₁ : (8:ℚ) ≤ |(a i t:ℚ)-(a j t:ℚ)| := by
      rw [← Int.cast_sub,ratAbs]
      exact_mod_cast b
    refine ⟨t,?_⟩
    by_contra! fail
    exact (not_lt_of_ge a₁) (abs_lt.mpr (by
      constructor <;> linarith [abs_le.mp (up i t),abs_le.mp (up j t),abs_lt.mp fail]))
  exact (sample v g reg low (6*L) dist (small.trans_lt (sampleSize d L))).trans
    (sampleDegree d k h pos)

/-- A set of sites contained in the one-step enlargement of a fixed
horizontal orbit in polynomial coordinates. -/
def Trace (m : Scheme G d) (f : Vec h → Vec d) (r : Table d) (z : Vec d)
    (w : Width d) (x : Vec d) :=
  ∃ v : Vec h, Near 1 (site w (trim m r (m.mult (f v) z))) x

def Sparse (L B : ℕ) (U : Set (Vec d)) :=
  ∀ t : Vec d, AtMost (U ∩ cube L t) B

theorem traceCount (m : Scheme G d) (p : Regular (axes h) f) :
    ∃ c : ℕ, ∀ s : ℕ, 2 ≤ s → ∀ r : Table d, Starts r → Short s r →
      ∀ w : Width d, (∀ i, 0 < w i) → ∀ z : Vec d, ∀ L : ℕ, 1 ≤ L →
      Sparse L (s^c * L^(3*h)) {x | Trace m f r z w x} := by
  obtain ⟨k,deg⟩ := m.readDegree p
  have c₁ := (((Controlled.const 2).mul .id).add (.const 1)).power d
  obtain ⟨c,hc⟩ := (c₁.mul (.const ((2*8+1)^d))).mul (.const (countFactor d k ^ h))
  refine ⟨c,?_⟩
  intro s hs r hr sr w pw z L pos t
  let F (v : Vec h) := trim m r (m.mult (f v) z)
  let A := {x : Vec d | Size s x} ×ˢ {x : Vec d | Size 8 x}
  let U (a : Vec d × Vec d) := {x ∈ cube L t | ModTag x = a.2 ∧
    ∃ v : Vec h, residue r (F v) = a.1 ∧ Near 1 (site w (F v)) x}
  have cnt (a : Vec d × Vec d) (_ : a ∈ A) : AtMost (U a) (countFactor d k ^ h * L^(3*h)) := by
    have bb := (cube_bound L t).sub (show U a ⊆ cube L t from fun _ u => u.1)
    let : Fintype (U a) := bb.1.fintype
    have card : Fintype.card (U a) = (U a).ncard := by
      rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    choose v tag link using fun i : U a => i.property.2.2
    refine ⟨bb.1,card ▸ ?_⟩
    refine uniformSample v (fun i => F (v i)) (deg v r hr z a.1 tag)
      (fun i => i.val) pw (card.trans_le bb.2) pos ?_ ?_ link
    · exact fun i j => Near.trans i.property.1 (Near.symm j.property.1)
    exact fun i j e => different (i.property.2.1.trans j.property.2.1.symm)
      (fun eq => e (Subtype.ext eq))
  have u := atMostUnion (atMostProd (size_bound d s) (size_bound d 8)) cnt
  have b := Nat.mul_le_mul_right (L^(3*h)) (hc s hs)
  rw [Nat.mul_assoc _ (countFactor d k ^ h)] at b
  apply (u.weaken b).sub
  rintro x ⟨⟨v,near⟩,e⟩
  exact mem_iUnion₂.mpr ⟨(residue r (F v),ModTag x),
    ⟨residue_size sr (reduced _ hr _),tag_size _⟩,e,rfl,v,rfl,near⟩

end Weiss.Box
