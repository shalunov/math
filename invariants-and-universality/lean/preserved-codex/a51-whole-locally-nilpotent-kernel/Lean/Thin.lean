module

public import Suffix

/-!
Backward path counts. Different segmentations with the same product need
not define disjoint events. All unions below use upper bounds. Each
additional letter gives a geometric charge against the unused length.
-/
@[expose] public section
noncomputable section
namespace Weiss.Ordered

open Classical Set
open scoped Pointwise

variable {G X I : Type*} [Group G] [MulAction G X]
    {D : Alphabet G} {V A : Set X} {k n j l q a : ℕ} {e : ℤ}

theorem unionCounts (s : Finset I) (U : I → Set X)
    {f : I → ℚ} (h : ∀ i ∈ s, ((U i).ncard : ℚ) ≤ f i) :
    ((⋃ i ∈ s, U i).ncard : ℚ) ≤ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s m ih =>
    rw [Finset.set_biUnion_insert,Finset.sum_insert m]
    refine le_trans (b := ((U i).ncard : ℚ) + (⋃ i ∈ s, U i).ncard) ?_
      (add_le_add (h i (Finset.mem_insert_self _ _))
        (ih fun i r => h i (Finset.mem_insert_of_mem r)))
    exact_mod_cast ncard_union_le _ _

theorem extendCounts (A : Set X) (s : Finset I) (U : I → Set X)
    (inc : A ⊆ ⋃ i ∈ s, U i) {f : I → ℚ} (h : ∀ i ∈ s, ((A ∩ U i).ncard : ℚ) ≤ f i) :
    (A.ncard : ℚ) ≤ ∑ i ∈ s, f i := by
  have u := unionCounts s (fun i => A ∩ U i) h
  have v : (⋃ i ∈ s, A ∩ U i) = A := by
    rw [← inter_iUnion₂]
    exact inter_eq_self_of_subset_left inc
  rw [v] at u
  exact u

theorem geometric (d m : ℕ) :
    (∑ i ∈ Finset.range (m+1), (d:ℚ)^i * (2*((d:ℚ)+1))^(m-i)) ≤
      2 * (2*((d:ℚ)+1))^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero,one_mul,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
    have u : ∑ i ∈ Finset.range (m+1), (d:ℚ)^(i+1)*(2*((d:ℚ)+1))^(m-i) =
        (d:ℚ) * ∑ i ∈ Finset.range (m+1), (d:ℚ)^i*(2*((d:ℚ)+1))^(m-i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ',mul_assoc]
    rw [u,pow_succ _ m]
    have z : 0 ≤ (2*((d:ℚ)+1))^m := by positivity
    linarith [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℚ) d)]

omit [MulAction G X] in
theorem countChildren {B : Set X} (t : Test D) (m : ℕ)
    (U : ℕ → (G × Multiplicative ℤ) → Set X)
    (inc : ∀ x ∈ B, ∃ k ≤ m, ∃ g ∈ D^k, x ∈ U k g)
    {r : ℚ} (pos : 0 ≤ r)
    (h : ∀ k ≤ m, ∀ g ∈ D^k, ((B ∩ U k g).ncard : ℚ) ≤ (scale D : ℚ)^(m-k) * r) :
    (B.ncard : ℚ) ≤ 2 * (scale D : ℚ)^m * r := by
  let F (k : ℕ) := (t.pow k).fin.toFinset
  let L (k : ℕ) := ⋃ g ∈ F k, U k g
  have inL : B ⊆ ⋃ k ∈ Finset.range (m+1), L k := by
    intro x hx
    obtain ⟨k,v,g,d,w⟩ := inc x hx
    exact mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (by omega),
      mem_iUnion₂.mpr ⟨g,(t.pow k).fin.mem_toFinset.mpr d,w⟩⟩
  let f (k : ℕ) := (D.ncard:ℚ)^k * (scale D:ℚ)^(m-k) * r
  have st (k) (hk : k ∈ Finset.range (m+1)) : ((B ∩ L k).ncard : ℚ) ≤ f k := by
    have a := Finset.mem_range.mp hk
    have b := unionCounts (F k) (fun g => B ∩ U k g) (f := fun _ => (scale D:ℚ)^(m-k)*r)
      (fun g hg => h k (by omega) g ((t.pow k).fin.mem_toFinset.mp hg))
    rw [← inter_iUnion₂, Finset.sum_const,nsmul_eq_mul] at b
    have v : ((F k).card : ℚ) ≤ (D.ncard:ℚ)^k := by
      have c := countPow t k
      rw [ncard_eq_toFinset_card _ (t.pow k).fin] at c
      exact_mod_cast c
    unfold f
    rw [mul_assoc]
    exact b.trans (mul_le_mul_of_nonneg_right v (by positivity))
  refine (extendCounts B _ L inL st).trans ?_
  unfold f
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ pos
  simpa only [scale,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using geometric D.ncard m

def estimate (D : Alphabet G) (H K j n : ℕ) : ℚ :=
  (K : ℚ) / (2:ℚ)^n + 8 * H * (decay D : ℚ)^j

omit [Group G] in
theorem estimate_pos (D : Alphabet G) (H K j n : ℕ) : 0 ≤ estimate D H K j n := by
  unfold estimate
  positivity

omit [Group G] in
theorem stepArithmetic {H K : ℕ} {u v : ℚ} 
    (h : ((decay D : ℚ)^j)⁻¹ * u ≤
      ((decay D : ℚ)^j)⁻¹ * v / alphabetSize D + 4 * H)
    (k : v ≤ 2 * (scale D : ℚ)^(l+2) * estimate D H K (j+1) n) :
    u ≤ (scale D : ℚ)^l * estimate D H K j (n+1) := by
  let r : ℚ := scale D
  let b : ℚ := decay D
  have rp : 1 ≤ r := by unfold r; exact_mod_cast (show 1 ≤ scale D from scale_pos _)
  have bp : 1 ≤ b := by unfold b; exact_mod_cast (show 1 ≤ decay D from decay_pos _)
  have r0 : 0 < r := by linarith
  have b0 : 0 < b := by linarith
  have z : (alphabetSize D : ℚ) = 4*r^2*b := by
    simp only [r,b,alphabetSize,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  change (b^j)⁻¹*u ≤ (b^j)⁻¹*v / alphabetSize D + 4*H at h
  have hh : u ≤ v/(4*r^2*b) + 4*H*b^j := by
    have x := mul_le_mul_of_nonneg_left h (show 0 ≤ b^j by positivity)
    rw [mul_add,← mul_div_assoc,← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (by positivity),one_mul,one_mul,z] at x
    linarith
  have L : v/(4*r^2*b) ≤ (2*r^(l+2)*estimate D H K (j+1) n)/(4*r^2*b) :=
    div_le_div_of_nonneg_right k (by positivity)
  have a : 4*(H:ℚ)*b^j ≤ r^l * (4*H*b^j) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ rp)
  have d : (K : ℚ) / b ≤ K := div_le_self (by positivity) bp
  refine hh.trans ((add_le_add L a).trans ?_)
  change _ ≤ r^l * estimate D H K j (n+1)
  calc
    _ = r^l * (((K : ℚ)/b) / 2^(n+1) + 8*H*b^j) := by
      unfold estimate
      change 2*r^(l+2) * (K / 2^n + 8*H*b^(j+1)) / _ + _ = _
      rw [pow_add,pow_succ b,pow_succ (2:ℚ) n]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right d (by positivity)) le_rfl) (by positivity)

variable [MeasurableSpace X] {P Q : Tile G X}

def pointsIn (D : Alphabet G) (e : ℤ) (V : Set X) (n l : ℕ)
    (Q : Tile G X) (s : G) (z : X) :=
  {x | Fast D (-e) V n l x ∧ Q.cut (s • x) = z}

theorem lastBound (D : Alphabet G) (e : ℤ) (V : Set X) (l : ℕ) (Q : Tile G X)
    (s : G) (z : X) : (pointsIn D e V 0 l Q s z).ncard ≤ Q.size := by
  have h := Q.bound z
  exact (ncard_le_ncard_of_injOn (s := pointsIn D e V 0 l Q s z)
    (fun x => s • x) (fun _ v => v.2) (MulAction.injective s).injOn h.1).trans h.2

variable {f : X → Fin (alphabetSize D)}

theorem propagate (t : Test D)
    (bal : ∀ s c y, Ranked.Balanced V P Q D e q f s c y)
    (c : Fin (alphabetSize D)) (z : X) (n j l : ℕ) (depth : j+n = q) (slack : l ≤ 2*j)
    (s : G × Multiplicative ℤ) (hs : s ∈ D^(2*j-l)) :
    ((pointsIn D e (V ∩ {x | f x = c}) n l Q s.1 z).ncard : ℚ) ≤
      (scale D : ℚ)^l * estimate D P.size Q.size j n := by
  induction n generalizing j l s with
  | zero =>
    have b := lastBound D e (V ∩ {x | f x = c}) l Q s.1 z
    refine (show ((pointsIn D e (V ∩ {x | f x = c}) 0 l Q s.1 z).ncard : ℚ) ≤ Q.size
      by exact_mod_cast b).trans ?_
    have u : (1:ℚ) ≤ scale D := by exact_mod_cast (show 1 ≤ scale D from scale_pos _)
    refine le_trans ?_ (le_mul_of_one_le_left (estimate_pos _ _ _ _ _) (one_le_pow₀ u))
    rw [estimate,pow_zero,div_one]
    exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    have p : s ∈ D^(2*j) := pow_subset_pow_right t.one (Nat.sub_le _ _) hs
    let w : Suffix D q := ⟨⟨j,by omega⟩,⟨l,Nat.lt_succ_of_le slack⟩,⟨s,p⟩⟩
    let A := V ∩ {x | f x = c}
    let B := {x | x ∈ V ∧ hit Q w x = z ∧ marked e V f w c x}
    have m (x : X) : marked e V f w c x ↔
        ∃ k ≤ l+2, ∃ g, Word D k (-e) g ∧ Fast D (-e) A n (l+2-k) (g • x) := by
      change (∃ k ≤ l+2, ∃ g, Word D k (-e) g ∧
        Fast D (-e) A (q-j-1) (l+2-k) (g • x)) ↔ _
      rw [show q-j-1=n by omega]
    have same : {x | x ∈ V ∧ f x = c ∧ hit Q w x = z ∧ marked e V f w c x} =
        pointsIn D e A (n+1) l Q s.1 z := by
      ext x
      rw [pointsIn,mem_ofPred_eq,mem_ofPred_eq,Fast,m]
      exact ⟨fun ⟨hx,u,b,k⟩ => ⟨⟨⟨hx,u⟩,k⟩,b⟩,fun ⟨⟨⟨hx,u⟩,k⟩,b⟩ => ⟨hx,u,b,k⟩⟩
    have r := bal w c z
    unfold Ranked.Balanced RowBound at r
    rw [same,Fintype.card_fin] at r
    apply stepArithmetic (v := B.ncard) r
    let U (k : ℕ) (g : G × Multiplicative ℤ) :=
      {x : X | Fast D (-e) A n (l+2-k) (g.1 • x)}
    refine countChildren t (l+2) U ?_ (estimate_pos _ _ _ _ _) ?_
    · intro x hx
      obtain ⟨k,u,g,y,r⟩ := (m x).mp hx.2.2
      exact ⟨k,u,_,y,r⟩
    intro k hk g hg
    have st : s * g⁻¹ ∈ D^(2*(j+1)-(l+2-k)) := by
      rw [show 2*(j+1)-(l+2-k) = 2*j-l+k by omega,pow_add]
      exact mul_mem_mul hs ((t.pow _).inv hg)
    have inc : (B ∩ U k g).ncard ≤
        (pointsIn D e A n (l+2-k) Q (s*g⁻¹).1 z).ncard := by
      have fin : (pointsIn D e A n (l+2-k) Q (s*g⁻¹).1 z).Finite := by
        have fu := Q.bound z
        exact ((fu.1.image (fun x => ((s*g⁻¹).1)⁻¹ • x))).subset
          (fun x h => ⟨_,h.2, inv_smul_smul _ _⟩)
      refine ncard_le_ncard_of_injOn (fun x => g.1 • x) ?_ (MulAction.injective _).injOn fin
      intro x hx
      refine ⟨hx.2,?_⟩
      change Q.cut ((s.1 * g.1⁻¹) • (g.1 • x)) = z
      rw [mul_smul,inv_smul_smul]
      exact hx.1.2.1
    exact le_trans (Nat.cast_le.mpr inc) (ih (j+1) (l+2-k) (by omega) (by omega) _ st)

theorem thin (t : Test D)
    (bal : ∀ s c y, Ranked.Balanced V P Q D e q f s c y) (endCost : Q.size ≤ 2^q)
    (c : Fin (alphabetSize D)) (z : X) :
    {x | Fast D (-e) (V ∩ {x | f x = c}) q 0 x ∧ Q.cut x = z}.ncard ≤ 1+8*P.size := by
  have h := propagate t bal c z q 0 0 (by omega) le_rfl 1 ((t.pow _).one)
  simp only [pointsIn,Prod.fst_one,one_smul,pow_zero,one_mul,estimate,mul_one] at h
  have a : (Q.size : ℚ) / 2^q ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast endCost)
  exact_mod_cast h.trans (add_le_add a le_rfl)

end Weiss.Ordered
end
end
