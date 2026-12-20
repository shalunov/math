module
public import SKFBracket

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem transport_zero (F G : ℝ → ℝ) (d : ℝ) (h : controlledLog C F) :
    transportCell F d 0 G = G := by
  funext x
  have := heat_draw_prob h d 0 x
  simp [transportCell]

theorem transport_merge (h : controlledLog C F) (g : Tame G) (p : 0 ≤ d)
    (e : t^2 = a^2+s^2) :
    transportCell (massStep d s F) d a (transportCell F d s G) = transportCell F d t G := by
  funext x
  have m : Measurable (scored F d G) := (measurable_const.mul h.1).exp.mul g.1
  have j : Integrable (fun z => scored F d G (x+t*z)) (gaussianReal 0 1) := by
    obtain ⟨b,L,o⟩ := g
    exact ((heat_light_one h t x).2 d).mul_bdd (c:=L)
      (b.comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.norm_eq_abs _).trans_le (o _))
  have y := scored_eq (heat_step_bound h s p) (transportCell F d s G) d a x
  rw [combine_step h p e] at y
  apply mul_left_cancel₀ (Real.exp_pos (d*massStep d t F x)).ne'
  change scored (massStep d t F) d (transportCell (massStep d s F) d a (transportCell F d s G)) x = scored (massStep d t F) d (transportCell F d t G) x
  rw [y,scored_eq h,merge_integral e x m j]
  simp_rw [scored_eq h]

theorem march_block (h : controlledLog C F) (p : inMass w) (g : Tame G) (u : 0 ≤ d)
    (i n : ℕ) (a : ∀ l ∈ Set.Ico i (i+n), w l = d)
    (e : t^2 = (n:ℝ)*s^2) :
    (∫ y, G y ∂march w s (i+n) F) =
      ∫ x, transportCell F d t G x ∂march w s i (massStep d t F) := by
  induction n generalizing C F G t with
  | zero =>
    have v : t = 0 := by simpa using e
    rw [v,Nat.add_zero,step_zero,transport_zero _ _ _ h]
  | succ n ih =>
    have j := heat_step_bound h s u
    have b := transport_tame h u s g
    have := march_prob (w:=w) j (fun _ => (p _).1) s (i+n)
    have v : (Real.sqrt n*s)^2 = (n:ℝ)*s^2 := by rw [mul_pow,Real.sq_sqrt (by positivity)]
    have m : t^2 = (Real.sqrt n*s)^2+s^2 := by rw [v,e];push_cast;ring
    rw [← Nat.add_assoc,march_succ,a _ ⟨by omega,by omega⟩,(advance_facts h u s _).2 G g,
      ih j b (fun l hl => a l ⟨hl.1,lt_trans hl.2 (by omega)⟩) v,transport_merge h g u m,
      combine_step h u m]

theorem suffix_segment (w : ℕ → ℝ) (s : ℝ) (F : ℝ → ℝ)
    (i n k : ℕ) (u : i+n ≤ k) :
    suffix F w s k i = heatTower (fun j => w (j+i)) (fun _ => s) n (suffix F w s k (i+n)) := by
  unfold suffix
  rw [tower_cut _ s F (show n ≤ k-i by omega),show k-i-n=k-(i+n) by omega]
  simp only [show ∀ j : ℕ, j+n+i=j+(i+n) by intro;omega]

-- REPORTS
end SK
end
end
#check SK.transport_zero
#print axioms SK.transport_zero
#check SK.transport_merge
#print axioms SK.transport_merge
#check SK.march_block
#print axioms SK.march_block
#check SK.suffix_segment
#print axioms SK.suffix_segment
