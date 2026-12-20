module
public import SKContinuumPressure
public import SKStaticCoordinate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {n : ℕ}

def cloneSiteCube (e : Equiv.Perm (Fin n)) (x : Cube n) : Cube n :=
  fun i=>x (e.symm i)

def cloneSiteCubeEquiv (e : Equiv.Perm (Fin n)) : Equiv.Perm (Cube n) where
  toFun := cloneSiteCube e
  invFun := cloneSiteCube e.symm
  left_inv x := funext (fun i=>by simp [cloneSiteCube])
  right_inv x := funext (fun i=>by simp [cloneSiteCube])

set_option backward.isDefEq.respectTransparency false in
def cloneSiteTape (e : Equiv.Perm (Fin n)) : (k : ℕ)→Tape n k→Tape n k
  | 0, w=>w
  | k+1,w=>(e w.1,w.2.1,cloneSiteTape e k w.2.2)

def cloneSiteHistory (e : Equiv.Perm (Fin n)) (p : History n) : History n :=
  record (cloneSiteCube e p.start) p.count (cloneSiteTape e p.count p.tape)

theorem clone_site_flip (e : Equiv.Perm (Fin n)) (j : Fin n) (x : Cube n) :
    cloneSiteCube e (Micro.flip j x)=Micro.flip (e j) (cloneSiteCube e x) := by
  funext i
  have h : e.symm i=j ↔ i=e j := by
    constructor
    · intro hj
      rw [← hj,e.apply_symm_apply]
    · rintro rfl; simp
  simp [cloneSiteCube,Micro.flip,h]

set_option backward.isDefEq.respectTransparency false in
theorem clone_site_pathAt (e : Equiv.Perm (Fin n)) (t : ℝ) {k : ℕ} (x : Cube n) (w : Tape n k) :
    pathAt t (cloneSiteCube e x) k (cloneSiteTape e k w) =
      cloneSiteCube e (pathAt t x k w) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      rw [cloneSiteTape,pathAt.eq_2,pathAt.eq_2]
      by_cases h : t<w.2.1
      · simp only [h,if_pos]
      · simp only [h,if_false]
        rw [← clone_site_flip,ih]

set_option backward.isDefEq.respectTransparency false in
theorem clone_site_finish (e : Equiv.Perm (Fin n)) {k : ℕ} (x : Cube n) (w : Tape n k) :
    finish (cloneSiteCube e x) k (cloneSiteTape e k w) =
      cloneSiteCube e (finish x k w) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      rw [cloneSiteTape,finish.eq_2,finish.eq_2,← clone_site_flip,ih]

theorem clone_site_spin_path (e : Equiv.Perm (Fin n)) (p : History n) (t : ℝ) :
    spinPath (cloneSiteHistory e p) t=cloneSiteCube e (spinPath p t) :=
  clone_site_pathAt e t p.start p.tape

theorem clone_site_spin (e : Equiv.Perm (Fin n)) (p : History n) (i : Fin n) (t : ℝ) :
    spin (cloneSiteHistory e p) i t=spin p (e.symm i) t := by
  unfold spin
  rw [clone_site_spin_path]
  rfl

theorem clone_site_mean (e : Equiv.Perm (Fin n)) (p : History n) (i : Fin n) (β : ℝ) :
    timeMean β i (cloneSiteHistory e p)=timeMean β (e.symm i) p := by
  unfold timeMean
  simp_rw [clone_site_spin]

theorem clone_site_overlap (e : Equiv.Perm (Fin n)) (x y : Cube n) :
    overlap (cloneSiteCube e x) (cloneSiteCube e y)=overlap x y := by
  unfold overlap
  have h := e.symm.sum_comp (fun i=>SK.s x i*SK.s y i)
  exact congrArg (fun z : ℝ=>z/n) h

theorem clone_site_Rblock (e : Equiv.Perm (Fin n)) (p r : History n) (β : ℝ) :
    Rblock β (cloneSiteHistory e p) (cloneSiteHistory e r)=Rblock β p r := by
  apply Lp.ext
  filter_upwards [(cross_mem β (cloneSiteHistory e p) (cloneSiteHistory e r)).coeFn_toLp,
    (cross_mem β p r).coeFn_toLp] with x hx hy
  unfold Rblock
  rw [hx,hy]
  unfold crossQ
  rw [clone_site_spin_path,clone_site_spin_path,clone_site_overlap]

def cloneSiteBonds (e : Equiv.Perm (Fin n)) : Equiv.Perm (Bond n) :=
  Equiv.prodCongr e e

def cloneSiteSampleEquiv (e : Equiv.Perm (Fin n)) :
    Sample n ≃ᵐ Sample n :=
  MeasurableEquiv.piCongrLeft (fun _ : Bond n=>ℝ) (cloneSiteBonds e)

theorem clone_site_disorder (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (cloneSiteSampleEquiv e) (disorder n) (disorder n) :=
  measurePreserving_piCongrLeft (fun _ : Bond n=>gaussianReal 0 1) (cloneSiteBonds e)

theorem clone_site_energy (e : Equiv.Perm (Fin n)) (g : Sample n) (x : Cube n) :
    energy (cloneSiteSampleEquiv e g) (cloneSiteCube e x)=energy g x := by
  unfold energy
  apply congrArg (fun z : ℝ=>-(Real.sqrt (2*n))⁻¹*z)
  symm
  apply Fintype.sum_equiv (cloneSiteBonds e)
  intro p
  have hg : (cloneSiteSampleEquiv e g) (cloneSiteBonds e p)=g p := by
    unfold cloneSiteSampleEquiv
    exact MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Bond n=>ℝ) (cloneSiteBonds e) g p
  have hx : bond (cloneSiteCube e x) (cloneSiteBonds e p)=bond x p := by
    rcases p with ⟨i,j⟩
    simp [bond,cloneSiteBonds,cloneSiteCube,SK.s]
  rw [hg,hx]

theorem clone_site_action (e : Equiv.Perm (Fin n)) (g : Sample n) (p : History n) (β : ℝ) :
    Gaction β (cloneSiteSampleEquiv e g) (cloneSiteHistory e p)=Gaction β g p := by
  rw [action_integral,action_integral]
  apply integral_congr_ae
  refine Eventually.of_forall fun u=>?_
  change -β*energy (cloneSiteSampleEquiv e g) (spinPath (cloneSiteHistory e p) (β*u)) =
    -β*energy g (spinPath p (β*u))
  rw [clone_site_spin_path,clone_site_energy]

theorem clone_site_mark_weight (e : Equiv.Perm (Fin n)) (g : Sample n) (p : History n)
    (β l a : ℝ) (K : Kern) :
    pathWeight β l a K (cloneSiteSampleEquiv e g) (cloneSiteHistory e p)=pathWeight β l a K g p := by
  unfold pathWeight markTerm Qblock
  rw [clone_site_action,clone_site_Rblock]

end SK
end
end
#print axioms SK.clone_site_spin_path
#print axioms SK.clone_site_Rblock
#print axioms SK.clone_site_disorder
#print axioms SK.clone_site_mark_weight
