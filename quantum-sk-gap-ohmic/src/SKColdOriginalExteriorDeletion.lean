module
public import SKColdExteriorOrderedFold
public import SKColdPhysicalMajorantAllFine

@[expose] public section
noncomputable section
open Finset Set MeasureTheory Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold.Current
open Winding

/-- Literal deletion of exterior retarded labels on an original open
mesh. All nearest free transitions survive, even outside the crop. -/
def openExteriorDelete {n : ℕ} (Γ h : ℝ) (K : ℝ→ℝ)
    (a : Fin (n+1)) (R : ℝ) : MeshEdge n→ℝ :=
  fun e => match e with
  | .inl i => openMeshJ Γ h K (fun i=>h*(i.val:ℝ)) (.inl i)
  | .inr (i,j) => if R < |h*((i.val:ℝ)-a.val)| ∨ R < |h*((j.val:ℝ)-a.val)| then 0
    else openMeshJ Γ h K (fun i=>h*(i.val:ℝ)) (.inr (i,j))

def openExteriorPair {n : ℕ} (Γ h : ℝ) (K : ℝ→ℝ)
    (a b : Fin (n+1)) (R : ℝ) : ℝ :=
  spinExpect (bondAction (meshSrc n) (meshDst n) (openExteriorDelete Γ h K a R))
    (endpointParity a b)

set_option maxHeartbeats 700000 in
/-- Physical current removal controls the true original open interval
by its original retarded crop and two ordinary-time renewal tails.
Kcut is any even nonnegative pointwise sub-bath of K; thus the
literal finite covering cutoff, not just the full bath, is covered. -/
theorem original_open_exterior_deletion_at_mesh
    {Γ h : ℝ} (hΓ : 0<Γ) (hh : 0<h) {K B : ℝ→ℝ}
    (he : Function.Even K)
    (hBe : Function.Even B) (hBn : ∀ s,0≤B s) (hBK : ∀ s,B s≤K s)
    (hA : ∀ (n : ℕ) (a b : Fin (n+1)),
      ENNReal.ofReal (originalMeshPair Γ h K (fun i=>h*(i.val:ℝ)) a b)≤
        physicalRenewal Γ K h ((b.val:ℤ)-a.val)/ENNReal.ofReal h)
    (n : ℕ) (a b : Fin (n+1)) (R : ℝ) :
      ENNReal.ofReal (originalMeshPair Γ h B (fun i=>h*(i.val:ℝ)) a b) ≤
        ENNReal.ofReal (openExteriorPair Γ h B a b R) +
        mass (physicalBath K h) *
          (tail h R (physicalRenewal Γ K h) +
            tail h (R-|h*((b.val:ℝ)-a.val)|) (physicalRenewal Γ K h)) := by
  let x (i : Fin (n+1)) := h*(i.val:ℝ)
  let e : Fin (n+1) ↪ ℤ :=
    ⟨fun i=>(i.val:ℤ)-a.val,fun i j hp=>Fin.ext (by
      change (i.val:ℤ)-a.val=(j.val:ℤ)-a.val at hp
      omega)⟩
  let z : ℤ := e b
  let Full : MeshEdge n→ℝ := openMeshJ Γ h B x
  let L : MeshEdge n→ℝ := openExteriorDelete Γ h B a R
  let H := bondAction (meshSrc n) (meshDst n) Full
  let C (i j : Fin (n+1)) := spinExpect H (endpointParity i j)
  let out (i j : Fin (n+1)) := R < |h*(e i:ℝ)| ∨ R < |h*(e j:ℝ)|
  let A (i j : Fin (n+1)) := if out i j then h^2*B (x i-x j) else 0
  let D : MeshEdge n→ℝ := Sum.elim (fun _=>0) (fun ij=>A ij.1 ij.2/2)
  have hcast (i : Fin (n+1)) : (e i:ℝ)=(i.val:ℝ)-a.val := by
    change (((i.val:ℤ)-(a.val:ℤ):ℤ):ℝ)=_
    push_cast
    rfl
  have hL (u : MeshEdge n) : 0≤L u := by
    cases u with
    | inl j => exact openMeshJ_nonneg hΓ hh hBn x (.inl j)
    | inr ij =>
      change 0≤(if R < |h*((ij.1.val:ℝ)-a.val)| ∨ R < |h*((ij.2.val:ℝ)-a.val)|
        then 0 else Full (.inr ij))
      split_ifs
      · exact le_rfl
      · exact openMeshJ_nonneg hΓ hh hBn x (.inr ij)
  have hAn (i j : Fin (n+1)) : 0≤A i j := by
    unfold A
    split_ifs
    · exact mul_nonneg (sq_nonneg h) (hBn _)
    · exact le_rfl
  have hD (u : MeshEdge n) : 0≤D u := by cases u with
    | inl j => exact le_rfl
    | inr ij => exact div_nonneg (hAn _ _) (by norm_num)
  have hLD : (fun u=>L u+D u)=Full := by
    funext u
    cases u with
    | inl j => change Full (.inl j)+0=Full (.inl j); ring
    | inr ij =>
      change (if R < |h*((ij.1.val:ℝ)-a.val)| ∨ R < |h*((ij.2.val:ℝ)-a.val)|
        then 0 else Full (.inr ij))+A ij.1 ij.2/2=Full (.inr ij)
      simp only [A,out,hcast]
      split_ifs <;> simp [Full,openMeshJ]
      ring
  have hAs (i j : Fin (n+1)) : A i j=A j i := by
    unfold A
    have hO : out j i ↔ out i j := or_comm
    have hs' : B (x j-x i)=B (x i-x j) := (congrArg B (by ring : x j-x i= -(x i-x j))).trans (hBe _)
    by_cases hu : out i j
    · rw [if_pos hu,if_pos (hO.mpr hu),hs']
    · rw [if_neg hu,if_neg (fun v=>hu (hO.mp v))]
  have hCs (i j : Fin (n+1)) : C i j=C j i := spin_expect_pair_swap H i j
  have hCn (i j : Fin (n+1)) : 0≤C i j :=
    div_nonneg (originalSpinPartition_nonneg _ _ (openMeshJ_nonneg hΓ hh hBn x) _)
      (spinPartition_empty_pos _).le
  have hvar := retarded_variation_le_full_rows (meshSrc n) (meshDst n) hL hD a b
  rw [hLD] at hvar
  have hh' :
      C a b - openExteriorPair Γ h B a b R ≤ ∑ i : Fin (n+1),∑ j : Fin (n+1),A i j*C a i*C b j := by
    refine hvar.trans_eq ?_
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [D,Sum.elim_inl,Sum.elim_inr,meshSrc,meshDst,zero_mul,Finset.sum_const_zero,zero_add]
    change (∑ i : Fin (n+1),∑ j : Fin (n+1),A i j/2*(C b j*C i a+C a j*C i b)) = _
    have heq (i j : Fin (n+1)) :
        C b j*C i a+C a j*C i b=C a i*C b j+C a j*C b i := by
      rw [hCs i a,hCs i b,mul_comm (C b j)]
    simp_rw [heq]
    exact double_ordered_half_fold A hAs (C a) (C b)
  let hE := ENNReal.ofReal h
  let U := physicalRenewal Γ K h
  let F (j : ℤ) := min hE (U j)
  let G (j : ℤ) := min hE (U (j-z))
  have hcap (u i : Fin (n+1)) :
      ENNReal.ofReal (h*C u i) ≤ min hE (U ((i.val:ℤ)-u.val)) := by
    apply le_min
    · exact ENNReal.ofReal_le_ofReal (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (normalized_spin_expect_le_one H _) hh.le)
    · have hCL : C u i ≤ originalMeshPair Γ h K x u i := by
        change spinExpect (bondAction (meshSrc n) (meshDst n) (openMeshJ Γ h B x))
          (endpointParity u i)≤_
        rw [←originalMeshPair_eq hΓ hh B x]
        exact originalMeshPair_monotone_bath hΓ hh hBn hBK x u i
      have hhh : hE≠0 := (ENNReal.ofReal_pos.mpr hh).ne'
      have hnf : hE≠∞ := ENNReal.ofReal_ne_top
      calc
        _ = hE*ENNReal.ofReal (C u i) := ENNReal.ofReal_mul hh.le
        _ ≤ hE*(U ((i.val:ℤ)-u.val)/hE) := mul_le_mul_of_nonneg_left
          ((ENNReal.ofReal_le_ofReal hCL).trans (hA n u i)) zero_le
        _ = _ := by rw [mul_comm,ENNReal.div_mul_cancel hhh hnf]
  have hF (i : Fin (n+1)) : ENNReal.ofReal (h*C a i)≤F (e i) := hcap a i
  have hG (i : Fin (n+1)) : ENNReal.ofReal (h*C b i)≤G (e i) := by
    have hz (i : Fin (n+1)) : e i-z=(i.val:ℤ)-b.val := by
      change ((i.val:ℤ)-a.val)-((b.val:ℤ)-a.val)=_
      omega
    simpa only [G,hz] using hcap b i
  let P (i j : ℤ) := (if R < |h*(i:ℝ)| ∨ R < |h*(j:ℝ)| then (1:ℝ≥0∞) else 0)*
    (physicalBath K h (i-j)*F i*G j/hE)
  have hT (i j : Fin (n+1)) :
      ENNReal.ofReal (A i j*C a i*C b j)≤P (e i) (e j) := by
    by_cases h' : out i j
    · change ENNReal.ofReal ((if out i j then _ else _) * _ * _)≤_
      rw [if_pos h']
      have hx : h*((e i-e j:ℤ):ℝ)=x i-x j := by
        push_cast
        simp only [hcast,x]
        ring
      have hBeq : B (x i-x j)≤K |h*((e i-e j:ℤ):ℝ)| := by
        rw [hx]
        by_cases h'':0≤x i-x j
        · rw [abs_of_nonneg h'']
          exact hBK _
        · rw [abs_of_neg (lt_of_not_ge h''),he _]
          exact hBK _
      have hhQ : ENNReal.ofReal (h*B (x i-x j))≤physicalBath K h (e i-e j) := by
        rw [physicalBath,symmetricSample,Function.comp_apply,←ENNReal.ofReal_mul hh.le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hBeq hh.le)
      have hy : h ^ 2*B (x i-x j)*C a i*C b j =
          (h*B (x i-x j)*(h*C a i)*(h*C b j))/h := by field_simp
      have expOut : R < |h*(e i:ℝ)| ∨ R < |h*(e j:ℝ)| := h'
      dsimp only [P]
      rw [if_pos expOut,one_mul,hy,ENNReal.ofReal_div_of_pos hh,
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hh.le (hBn _)) (mul_nonneg hh.le (hCn _ _))),
        ENNReal.ofReal_mul (mul_nonneg hh.le (hBn _))]
      exact ENNReal.div_le_div (mul_le_mul' (mul_le_mul' hhQ (hF i)) (hG j)) le_rfl
    · have hno : ¬ (R < |h*(e i:ℝ)| ∨ R < |h*(e j:ℝ)|) := h'
      simp only [A,if_neg h',zero_mul,ENNReal.ofReal_zero,P,if_neg hno]
      exact le_rfl
  have hE' :
      ∑ i : Fin (n+1),∑ j : Fin (n+1),ENNReal.ofReal (A i j*C a i*C b j) ≤
        mass (physicalBath K h)*(tail h R U+tail h (R-|h*(z:ℝ)|) U) := by
    exact (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hT i j))).trans
      ((finite_double_sum_le_lattice e P).trans
        (exterior_retarded_translated_rows hh z (physicalBath K h) F G U
          (fun _=>min_le_left _ _) (fun _=>min_le_left _ _)
          (fun _=>min_le_right _ _) (fun _=>min_le_right _ _)))
  have heL : 0≤openExteriorPair Γ h B a b R :=
    div_nonneg (originalSpinPartition_nonneg _ _ hL _) (spinPartition_empty_pos _).le
  rw [originalMeshPair_eq hΓ hh]
  change ENNReal.ofReal (C a b)≤_
  refine (ENNReal.ofReal_le_ofReal (by linarith only [hh'] :
    C a b ≤ openExteriorPair Γ h B a b R+∑ i : Fin (n+1),∑ j : Fin (n+1),A i j*C a i*C b j)).trans ?_
  have hhS : 0≤∑ i : Fin (n+1),∑ j : Fin (n+1),A i j*C a i*C b j :=
    Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>mul_nonneg
      (mul_nonneg (hAn _ _) (hCn _ _)) (hCn _ _)
  rw [ENNReal.ofReal_add heL hhS, ENNReal.ofReal_sum_of_nonneg (fun i _=>
    Finset.sum_nonneg fun j _=>mul_nonneg (mul_nonneg (hAn _ _) (hCn _ _)) (hCn _ _))]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (mul_nonneg (hAn _ _) (hCn _ _)) (hCn _ _))]
  have hz' : (z:ℝ)=(b.val:ℝ)-a.val := hcast b
  rw [← hz']
  exact add_le_add le_rfl hE'

/-- The exact physical mass assumption supplies the at-mesh comparison
on every sufficiently fine uniform physical mesh. -/
theorem original_open_exterior_deletion
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ)
    {K B : ℝ→ℝ} (hI : Integrable K) (he : Function.Even K) (hn : ∀ t,0≤K t)
    (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ)
    (hBe : Function.Even B) (hBn : ∀ s,0≤B s) (hBK : ∀ s,B s≤K s) :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h : ℝ, 0<h → h≤h₀ → ∀ (n : ℕ) (a b : Fin (n+1)) (R : ℝ),
      ENNReal.ofReal (originalMeshPair Γ h B (fun i=>h*(i.val:ℝ)) a b) ≤
        ENNReal.ofReal (openExteriorPair Γ h B a b R) +
        mass (physicalBath K h) *
          (tail h R (physicalRenewal Γ K h) +
            tail h (R-|h*((b.val:ℝ)-a.val)|) (physicalRenewal Γ K h)) := by
  obtain ⟨h₀,hh₀,hA⟩ := original_open_mesh_majorant_all_fine prior hΓ hI he hn hm hs
  exact ⟨h₀,hh₀,fun h hh hf=>original_open_exterior_deletion_at_mesh hΓ hh he hBe hBn hBK
    (hA h hh hf)⟩

end SKCold.Current
end

#print axioms SKCold.Current.original_open_exterior_deletion_at_mesh
#print axioms SKCold.Current.original_open_exterior_deletion
