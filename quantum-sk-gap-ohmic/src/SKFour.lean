module
public import SKLegal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Matrix Complex

/-- Chronological transfer at fixed placement, even for nonreal z. -/
def four (d : Cube n → ℝ) (Γ β : ℝ) (i j l r : Fin n) (u v w : ℝ) (z : ℂ) :=
  trace (energyExp (ham d Γ) (-(β + I*z*(u+v+w))) * Z i *
    energyExp (ham d Γ) (I*z*u) * Z j * energyExp (ham d Γ) (I*z*v) * Z l *
    energyExp (ham d Γ) (I*z*w) * Z r) / (partition (basis d Γ) β : ℂ)

def placed (d : Cube n → ℝ) (Γ β h a : ℝ) (i j : Fin n) (z : ℂ) :=
  if h < a then four d Γ β i j i j h (a-h) h z
  else four d Γ β i i j j a (h-a) a z

def spin (p : History n) (i : Fin n) (u : ℝ) := SK.s (spinPath p u) i

def localLag (p : History n) (i : Fin n) (u a : ℝ) := spin p i u * spin p i (u+a)
def sampleY (p : History n) (u a : ℝ) := (∑ i, localLag p i u a) / n

theorem four_axis (d : Cube n → ℝ) (Γ β : ℝ) (i j l r : Fin n) (u v w : ℝ) :
    four d Γ β i j l r u v w I =
      trace (propM d Γ (u+v+w) β * Z i * propM d Γ 0 u * Z j *
        propM d Γ 0 v * Z l * propM d Γ 0 w * Z r) / partition (basis d Γ) β := by
  simp only [four,I_mul_I,neg_one_mul,propM_energy,sub_zero,Complex.ofReal_sub,
    Complex.ofReal_add]
  simp only [sub_eq_add_neg]

theorem four_actual (d : Cube n → ℝ) {Γ β : ℝ} (hg : 0 ≤ Γ) (i j l r : Fin n)
    {a b c e : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (ce : c ≤ e) (eb : e ≤ β) :
    (∫ p, ((spin p i a * spin p j b * spin p l c * spin p r e : ℝ) : ℂ)
      ∂gibbsLoops d Γ β) = four d Γ β i j l r (b-a) (c-b) (e-c) I := by
  have ht := ordered_trace d hg (by linarith : 0 ≤ β)
    (m := [(a,Micro.sign i),(b,Micro.sign j),(c,Micro.sign l),(e,Micro.sign r)])
    ⟨ha,ab,bc,ce,eb⟩
  simp only [observe,markedM,show ∀ i : Fin n, diagonal (Micro.sign i) = Z i from fun _ => rfl,mul_one,← mul_assoc] at ht
  simp only [spin,Complex.ofReal_mul,sign_eq]
  rw [ht,trace_mul_comm]
  simp only [← Matrix.mul_assoc]
  rw [four_axis,show (b-a)+(c-b)+(e-c) = e-a by ring]
  have eq : propM d Γ e β * propM d Γ 0 a = propM d Γ (e-a) β := by
    rw [show propM d Γ 0 a = propM d Γ β (β+a) by
      unfold propM; rw [show β-(β+a)=0-a by ring],propM_join]
    unfold propM
    rw [show e-(β+a)=e-a-β by ring]
  rw [eq]
  simp only [propM,zero_sub,neg_sub]

theorem four_marks (d : Cube n → ℝ) {Γ β h a : ℝ} (hg : 0 ≤ Γ)
    (hh : 0 ≤ h) (ha : 0 ≤ a) (he : h+a ≤ β) (i j : Fin n) :
    (∫ p, ((localLag p i 0 a * localLag p j h a : ℝ) : ℂ)
      ∂gibbsLoops d Γ β) = placed d Γ β h a i j I := by
  unfold placed
  split
  · next u =>
    have e := four_actual d (β := β) hg i j i j (le_refl 0) hh (le_of_lt u) (by linarith : a ≤ h+a) he
    rw [sub_zero,show h+a-a=h by ring] at e
    refine Eq.trans ?_ e
    apply integral_congr_ae
    filter_upwards with p
    simp only [localLag,zero_add]
    push_cast
    ring
  · next u =>
    have e := four_actual d hg i i j j (le_refl 0) ha (le_of_not_gt u) (by linarith : h ≤ h+a) he
    rw [sub_zero,show h+a-h=a by ring] at e
    simpa only [localLag,zero_add,mul_assoc] using e

theorem shifted_square (d : Cube n → ℝ) {Γ β h a : ℝ} (hg : 0 ≤ Γ)
    (hh : 0 ≤ h) (ha : 0 ≤ a) (he : h+a ≤ β) (i j : Fin n) :
    (∫ p, ((localLag p i h a * localLag p j h a : ℝ) : ℂ) ∂gibbsLoops d Γ β) =
      ∫ p, ((localLag p i 0 a * localLag p j 0 a : ℝ) : ℂ) ∂gibbsLoops d Γ β := by
  have e := four_actual d hg i j i j hh le_rfl (by linarith : h ≤ h+a) le_rfl he
  have f := four_actual d hg i j i j (le_refl 0) le_rfl ha le_rfl (by linarith : a ≤ β)
  rw [sub_self,sub_self,show h+a-h=a by ring] at e
  rw [sub_self,sub_self,sub_zero] at f
  refine Eq.trans ?_ (e.trans (f.symm.trans ?_)) <;> apply integral_congr_ae <;>
    filter_upwards with p <;> simp only [localLag,zero_add] <;> push_cast <;> ring

-- REPORTS
end SK
end
end
#check SK.four_axis
#print axioms SK.four_axis
#check SK.four_actual
#print axioms SK.four_actual
#check SK.four_marks
#print axioms SK.four_marks
#check SK.shifted_square
#print axioms SK.shifted_square
