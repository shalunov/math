import FirstJump.Coding.Vertex

/-! Conditioning by translation within each stopping prefix. Only the
fresh block is flipped. This gives the signed identity even for arbitrary
real-valued tables, without selecting conditional expectations modulo null sets. -/
open Filter MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar fairHaar_translate)
open scoped Topology Classical
noncomputable section
namespace FirstJump.Coding

/-- Information determined by the indicated prefix. -/
def Reads {A : Type*} (m : ℕ) (F : Cantor → A) :=
  ∀ t u, Agree m t u → F t = F u

theorem Reads.mono {A : Type*} {m k : ℕ} {F : Cantor → A}
    (h : Reads m F) (le : m ≤ k) : Reads k F :=
  fun t u a => h t u fun i hi => a i (hi.trans_le le)

theorem Reads.continuous {A : Type*} [TopologicalSpace A] {m : ℕ} {F : Cantor → A}
    (h : Reads m F) : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun t =>
    (continuousAt_const (y := F t)).congr_of_eventuallyEq ?_
  filter_upwards [(PiNat.isOpen_cylinder _ t m).mem_nhds (PiNat.self_mem_cylinder t m)]
    with u hu
  exact h u t (PiNat.mem_cylinder_iff.mp hu)

theorem draw_reads (S : Schedule) (d : ℕ) :
    Reads (pos S (d+1)) (draw S d) := by
  intro t u h
  funext i
  exact h _ (by rw [pos_next]; exact Nat.add_lt_add_left i.isLt _)

private def mask (m : ℕ) {j : ℕ} (w : Word j) : Cantor :=
  fun k => if m ≤ k then if h : k-m < j then w ⟨k-m,h⟩ else false else false

private def shift (a t : Cantor) : Cantor :=
  fun k => if a k then !t k else t k

private theorem continuous_shift (a : Cantor) : Continuous (shift a) := by
  refine continuous_pi fun i => ?_
  exact (continuous_of_discreteTopology (f := fun b : Bool => if a i then !b else b)).comp
    (continuous_apply i)

private theorem agree_shift (m : ℕ) {j : ℕ} (w : Word j) (t : Cantor) :
    Agree m (shift (mask m w) t) t := by
  intro k hk
  simp [shift, mask, not_le.mpr hk]

private theorem bool_perm : ∀ a b : Bool, (if (if a then !b else b) then !b else b) = a := by decide

private def permute {j : ℕ} (u : Word j) : Word j ≃ Word j where
  toFun w i := if w i then !u i else u i
  invFun w i := if w i then !u i else u i
  left_inv w := funext fun i => bool_perm (w i) (u i)
  right_inv w := funext fun i => bool_perm (w i) (u i)

private theorem draw_shift (S : Schedule) (d : ℕ) (w : Word (S d).width) (t : Cantor) :
    draw S d (shift (mask (pos S d) w) t) = permute (draw S d t) w := by
  funext i
  simp [permute, draw, shift, mask, i.isLt]

/-- Exact averaging over the next block against *any* signed integrand
whose table is determined by the history. No assumption on the integrand
outside this finite information is required. -/
theorem fresh (S : Schedule) (d : ℕ) (F : Cantor → Word (S d).width → ℝ)
    (h : Reads (pos S d) F) :
    (∫ t, F t (draw S d t) ∂fairHaar) = ∫ t, avg (F t) ∂fairHaar := by
  let f := fun t => F t (draw S d t)
  let σ := fun w : Word (S d).width => shift (mask (pos S d) w)
  have cf : Continuous f := by
    apply Reads.continuous (m := pos S (d+1))
    intro t u a
    unfold f
    rw [h.mono (pos_mono S (Nat.le_succ d)) t u a, draw_reads S d t u a]
  have ci (w) : Integrable (fun t => f (σ w t)) fairHaar :=
    (cf.comp (continuous_shift _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eq (w) : (∫ t, f (σ w t) ∂fairHaar) = ∫ t, f t ∂fairHaar := by
    have m : Measurable (σ w) := (continuous_shift _).measurable
    rw [← integral_map m.aemeasurable cf.aestronglyMeasurable,
      show fairHaar.map (σ w) = fairHaar from fairHaar_translate _]
  have point (t) : avg (F t) = avg (fun w => f (σ w t)) := by
    unfold avg
    congr 1
    symm
    apply Fintype.sum_equiv (permute (draw S d t))
    intro w
    unfold f σ
    rw [h _ _ (agree_shift _ _ t), draw_shift]
  simp_rw [point]
  rw [show (fun t => avg (fun w => f (σ w t))) =
      (fun t => ((2 : ℝ)^(S d).width)⁻¹ * ∑ w, f (σ w t)) from rfl,
      integral_const_mul, integral_finsetSum _ (fun w _ => ci w)]
  simp_rw [eq]
  rw [Finset.sum_const, Finset.card_univ, card_word, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Every bit string of the fresh sample has its uniform mass even when
the preceding history is weighted by a signed function. -/
theorem uniform (S : Schedule) (d : ℕ) (W : Cantor → ℝ) (h : Reads (pos S d) W)
    (w : Word (S d).width) :
    (∫ t, if draw S d t = w then W t else 0 ∂fairHaar) =
      ((2:ℝ)^(S d).width)⁻¹ * ∫ t, W t ∂fairHaar := by
  have eq := fresh S d (fun t u => if u = w then W t else 0)
    (fun t u a => by simp only [h t u a])
  simpa only [avg, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_eq_mul,
    integral_const_mul] using eq

end FirstJump.Coding
