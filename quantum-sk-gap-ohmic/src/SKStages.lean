module
public import SKUniform

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Matrix Complex
def fixedZ (i : Fin n) : Frozen n :=
  ⟨fun _ => Z i, continuous_const, fun _ => Z_iso i⟩

def extendZ (P : Frozen n) (Γ x r : ℝ) (i : Fin n) : Frozen n :=
  ⟨fun J => P.act J * rot Γ J x r (Z i),
    P.cont.mul (((energy_cont Γ _).mul continuous_const).mul (energy_cont Γ _)),
    fun J => iso_mul (P.iso J) (rot_iso Γ J x r (Z_iso i))⟩

def slot (k : ℕ) (i : Fin n) (h : i ∈ S) : Word S :=
  ((spins n k).atSite i).enlarge (singleton_subset_iff.mpr h)

theorem slot_order (k : ℕ) (i : Fin n) (h : i ∈ S) : (slot k i h).order = k := by
  rw [slot,enlarge_order,LocalWord.deg]

theorem slot_eval (Γ : ℝ) (J : Bonds n) (k : ℕ) (i : Fin n) (h : i ∈ S) :
    (slot k i h).eval Γ J = (spins n k).mat Γ J i := by
  rw [slot,enlarge_eval];rfl

def siteCurve (Γ β x : ℝ) (i l m j : Fin n) (r s t : ℝ) : Moments := fun a b c =>
  averaged Γ β fun J => Z i * (rot Γ J x r ((spins n a).mat Γ J l) *
    rot Γ J x s ((spins n b).mat Γ J m)) * rot Γ J x t ((spins n c).mat Γ J j)

variable {Γ β : ℝ} (x : ℝ) (i l m j : Fin n)
  (hl : l ∈ ({i,j} : Finset (Fin n))) (hm : m ∈ ({i,j} : Finset (Fin n)))
include hl hm in
theorem stageA (Γ β u : ℝ) (a b c : ℕ) :
    siteCurve Γ β x i l m j u u u a b c =
      evolve Γ β x (fixedZ i) (((slot a l hl).mul (slot b m hm)).mul (slot c j (by simp))) u := by
  simp only [siteCurve,averaged,evolve,sampleRot,expectation,fixedZ,Word.eval,slot_eval,rot_mul,
    Matrix.mul_assoc]

include hm in
theorem stageB (Γ β r u : ℝ) (b c : ℕ) :
    siteCurve Γ β x i l m j r u u 0 b c =
      evolve Γ β x (extendZ (fixedZ i) Γ x r l) ((slot b m hm).mul (slot c j (by simp))) u := by
  simp only [siteCurve,averaged,evolve,sampleRot,expectation,fixedZ,extendZ,Word.eval,slot_eval,
    spins_zero,rot_mul,Matrix.mul_assoc]

theorem stageC (Γ β r s u : ℝ) (c : ℕ) :
    siteCurve Γ β x i l m j r s u 0 0 c =
      evolve Γ β x (extendZ (extendZ (fixedZ i) Γ x r l) Γ x s m)
        (slot c j (S := {i,j}) (by simp)) u := by
  simp only [siteCurve,averaged,evolve,sampleRot,expectation,fixedZ,extendZ,slot_eval,
    spins_zero,Matrix.mul_assoc]

variable (hg : 0 ≤ Γ) (hb : 0 ≤ β)
include hg hb
theorem evo_three (P : Frozen n) (u : ℝ) (a b c : Word S) :
    evolve Γ β x P ((a.mul b).mul c).ad u =
      evolve Γ β x P ((a.ad.mul b).mul c) u + evolve Γ β x P ((a.mul b.ad).mul c) u +
      evolve Γ β x P ((a.mul b).mul c.ad) u := by
  rw [evo_mul hg hb]
  exact congrArg (· + _) (evolve_split hg hb x P u _ _ _ (fun J => by
    simp only [Word.eval,delta_product,add_mul]))

include hl hm in
theorem siteA (u : ℝ) (a b c : ℕ) :
    HasDerivAt (fun v => siteCurve Γ β x i l m j v v v a b c)
      (I*x*(siteCurve Γ β x i l m j u u u (a+1) b c +
        siteCurve Γ β x i l m j u u u a (b+1) c + siteCurve Γ β x i l m j u u u a b (c+1))) u := by
  simp_rw [stageA x i l m j hl hm]
  have q := evolve_deriv hg hb x (fixedZ i)
    (((slot a l hl).mul (slot b m hm)).mul (slot c j (by simp))) u
  rw [evo_three x hg hb] at q
  exact q

include hm in
theorem siteB (r u : ℝ) (b c : ℕ) :
    HasDerivAt (fun v => siteCurve Γ β x i l m j r v v 0 b c)
      (I*x*(siteCurve Γ β x i l m j r u u 0 (b+1) c +
        siteCurve Γ β x i l m j r u u 0 b (c+1))) u := by
  simp_rw [stageB x i l m j hm]
  have q := evolve_deriv hg hb x (extendZ (fixedZ i) Γ x r l)
    ((slot b m hm).mul (slot c j (by simp))) u
  rw [evo_mul hg hb] at q
  exact q

theorem siteC (r s u : ℝ) (c : ℕ) :
    HasDerivAt (fun v => siteCurve Γ β x i l m j r s v 0 0 c)
      (I*x*siteCurve Γ β x i l m j r s u 0 0 (c+1)) u := by
  simp_rw [stageC]
  exact evolve_deriv hg hb x _ _ u

-- REPORTS
end SK
end
end
#check SK.slot_order
#print axioms SK.slot_order
#check SK.slot_eval
#print axioms SK.slot_eval
#check SK.stageA
#print axioms SK.stageA
#check SK.stageB
#print axioms SK.stageB
#check SK.stageC
#print axioms SK.stageC
#check SK.evo_three
#print axioms SK.evo_three
#check SK.siteA
#print axioms SK.siteA
#check SK.siteB
#print axioms SK.siteB
#check SK.siteC
#print axioms SK.siteC
