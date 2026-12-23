module
public import SharpRepairBound
public import AnalyticHull
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Free
import all SharpRepairPhysicalAccount
public section

open Filter Set Function MeasureTheory
open scoped ENNReal BigOperators
open InvariantsUniversality.Transport.SharpRepair
open InvariantsUniversality.HKLColoring
namespace InvariantsUniversality.Transport.Excision

def forbiddenExcision {X : Type*} {r : ℕ} (F : Setoid X) (E : Fin r → Setoid X) :
    Set (X×X) := {z | F.r z.1 z.2 ∧ ∀ h, ¬ (E h).r z.1 z.2}

private theorem finite_label_coordinates {X : Type*} {n : ℕ}
    (E : Setoid X) (x y : Fin n → X) :
    ∃ a b : Fin n → ℚ, ∀ i j, a i=b j ↔ E.r (x i) (y j) := by
  classical
  let w (z : Bool × Fin n) := if z.1 then y z.2 else x z.2
  let Q := Setoid.comap w E
  let _ : Finite (Quotient Q) := Finite.of_surjective _ Quotient.mk_surjective
  obtain ⟨u,hU⟩ := Countable.exists_injective_nat (Quotient Q)
  let a (i : Fin n) := (u (Quotient.mk Q (false,i)) : ℚ)
  let b (j : Fin n) := (u (Quotient.mk Q (true,j)) : ℚ)
  refine ⟨a,b,fun i j => ?_⟩
  have e : a i=b j ↔ Quotient.mk Q (false,i)=Quotient.mk Q (true,j) :=
    ⟨fun h => hU (Nat.cast_inj.mp h),congrArg fun z => (u z : ℚ)⟩
  refine e.trans ⟨fun h => @Quotient.exact _ Q _ _ h,fun h => ?_⟩
  exact @Quotient.sound _ Q _ _ h

open scoped BigOperators

private def excisionLeftCoeff {n r : ℕ} (a : Fin r → Fin n → ℚ)
    (i : Fin n) (s : Fin r → Bool) : ℚ := ∏ h, if s h then a h i else 1

private def excisionRightCoeff {n r : ℕ} (b : Fin r → Fin n → ℚ)
    (j : Fin n) (s : Fin r → Bool) : ℚ := ∏ h, if s h then 1 else -(b h j)

private def excisionPriceEval {n r : ℕ} (b : Fin r → Fin n → ℚ) (j : Fin n) :
    ((Fin r → Bool) → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ s, f s * excisionRightCoeff b j s
  map_add' f g := by simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c f := by simp [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

private theorem excisionPriceEval_coeffs {n r : ℕ} (a b : Fin r → Fin n → ℚ)
    (i j : Fin n) :
    excisionPriceEval b j (excisionLeftCoeff a i) = ∏ h, (a h i - b h j) := by
  classical
  change (∑ s : Fin r → Bool, (∏ h, if s h then a h i else 1) * (∏ h, if s h then 1 else -(b h j))) = _
  simp_rw [← Finset.prod_mul_distrib]
  let v (h : Fin r) (u : Bool) := (if u then a h i else 1) * (if u then 1 else -(b h j))
  change (∑ s : Fin r → Bool, ∏ h, v h (s h)) = _
  rw [← Fintype.prod_sum v]
  apply Finset.prod_congr rfl
  intro h _
  rw [Fintype.sum_bool]
  simp [v,sub_eq_add_neg]

/-- The triangular coefficient comparison behind the exact 2^r
bound, without any extra descriptive or topological assumptions. -/
private theorem excision_coeff_count {n r : ℕ} (a b : Fin r → Fin n → ℚ)
    (hDiag : ∀ i, ∀ h, a h i ≠ b h i)
    (hZero : ∀ i j, i<j → ∃ h, a h i=b h j) : n≤2^r := by
  classical
  have hNZ (j : Fin n) : excisionPriceEval b j (excisionLeftCoeff a j) ≠ 0 := by
    rw [excisionPriceEval_coeffs]
    exact Finset.prod_ne_zero_iff.2 fun h _ => sub_ne_zero.mpr (hDiag j h)
  have hZ (i j : Fin n) (h : i<j) : excisionPriceEval b j (excisionLeftCoeff a i) = 0 := by
    obtain ⟨k,hk⟩ := hZero i j h
    rw [excisionPriceEval_coeffs]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_eq_zero.mpr hk)
  have hInd : LinearIndependent ℚ (excisionLeftCoeff a) := by
    apply Fintype.linearIndependent_iff.2
    intro c hc i
    by_contra hi
    let S := Finset.univ.filter (fun j : Fin n => c j ≠ 0)
    have hS : S.Nonempty := ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ i,hi⟩⟩
    let j := S.max' hS
    have hj := (Finset.mem_filter.1 (S.max'_mem hS)).2
    have h : (∑ k, c k * excisionPriceEval b j (excisionLeftCoeff a k)) = 0 := by
      have he := congrArg (excisionPriceEval b j) hc
      simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using he
    rw [Finset.sum_eq_single j] at h
    · exact (mul_ne_zero hj (hNZ j)) h
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with e|e
      · rw [hZ k j e,mul_zero]
      · have hh : c k = 0 := by
          by_contra hn
          exact (not_le_of_gt e) (S.le_max' k (Finset.mem_filter.2 ⟨Finset.mem_univ k,hn⟩))
        rw [hh,zero_mul]
    · simp
  have hh := hInd.fintype_card_le_finrank
  simpa using hh

/-- A literal alternating array in the forbidden-equivalence relation
has at most 2^r entries. -/
theorem excision_array_count {X : Type*} {n r : ℕ} (F : Setoid X) (E : Fin r → Setoid X)
    (x y : Fin (n+1) → X)
    (hD : ∀ i, (x i,y i) ∈ forbiddenExcision F E)
    (hB : ∀ i : Fin n, (x i.succ,y i.castSucc) ∈ forbiddenExcision F E)
    (hZ : ∀ i j, i<j → (x i,y j) ∉ forbiddenExcision F E) :
    n+1 ≤ 2^r := by
  classical
  choose a b h using fun j => finite_label_coordinates (E j) x y
  have hX (i : Fin (n+1)) : F.r (x 0) (x i) := by
    refine Fin.induction (F.refl _) (fun j hj => ?_) i
    exact F.trans hj (F.trans (hD j.castSucc).1 (F.symm (hB j).1))
  have hF (i j : Fin (n+1)) : F.r (x i) (y j) :=
    F.trans (F.symm (hX i)) (F.trans (hX j) (hD j).1)
  refine excision_coeff_count a b (fun i k he => (hD i).2 k ((h k i i).mp he)) ?_
  intro i j hij
  have he : ¬ ∀ k, ¬ (E k).r (x i) (y j) := fun hh => hZ i j hij ⟨hF i j,hh⟩
  obtain ⟨k,hk⟩ := not_forall.mp he
  exact ⟨k,(h k i j).mpr (not_not.mp hk)⟩

theorem excision_depth_upper {X : Type*} {r : ℕ} (F : Setoid X) (E : Fin r → Setoid X) :
    physicalRepairDepth (forbiddenExcision F E) ≤ ((2^r-1 : ℕ) : ℝ≥0∞) := by
  classical
  rw [physicalRepairDepth_le_iff]
  intro p hp hs
  let n := p.length-1
  have hn : n+1 = p.length := by
    have hpos : 0 < p.length := List.length_pos_iff.mpr hp.1
    dsimp [n]
    omega
  let f (i : Fin (n+1)) : X×X := p.get (Fin.cast hn i)
  have hf : List.ofFn f = p := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hn
    · intro i h1 h2
      rw [List.getElem_ofFn]
      rfl
  have hD (i : Fin (n+1)) : ((f i).1,(f i).2) ∈ forbiddenExcision F E :=
    hp.2.1 (f i) (hf ▸ List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hB (i : Fin n) : ((f i.succ).1,(f i.castSucc).2) ∈ forbiddenExcision F E := by
    apply hp.2.2 ((f i.succ).1,(f i.castSucc).2)
    rw [← hf,pathBackward_ofFn]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have hNo (i j : Fin (n+1)) (hij : i<j) : ((f i).1,(f j).2) ∉ forbiddenExcision F E := by
    rw [← hf,isShortcutFree_iff_pairwise,List.pairwise_ofFn] at hs
    exact hs hij
  have hn' := excision_array_count F E (fun i => (f i).1) (fun i => (f i).2) hD hB hNo
  have hLe : n≤2^r-1 := by omega
  exact_mod_cast hLe

#print axioms excision_depth_upper



/-- Doubling actual forbidden coordinate labels. The old coordinate
labels in distinct halves are separated by parity. -/
private theorem triangular_excision_labels (r : ℕ) :
    ∃ a : Fin r → Bool → Fin (2^r) → ℕ,
      ∀ i j, (∀ h,a h false i ≠ a h true j) ↔ j ≤ i := by
  induction r with
  | zero =>
    refine ⟨fun h => Fin.elim0 h,fun i j => ?_⟩
    change Fin 1 at i j
    have he : i=j := Fin.eq_zero i |>.trans (Fin.eq_zero j).symm
    exact ⟨fun _ => he ▸ le_rfl,fun _ h => Fin.elim0 h⟩
  | succ r ih =>
    obtain ⟨a,ha⟩ := ih
    let n := 2^r
    have equ : 2^(r+1) = n+n := by rw [pow_succ]; change n*2=n+n; omega
    let mid (h : Fin r) (z : Bool) : Fin (n+n) → ℕ :=
      Fin.addCases (fun i => 2*a h z i) (fun i => 2*a h z i+1)
    let top (z : Bool) : Fin (n+n) → ℕ :=
      Fin.addCases (fun _ => if z then 1 else 0) (fun _ => if z then 0 else 2)
    let f (h : Fin (r+1)) (z : Bool) (i : Fin (2^(r+1))) : ℕ :=
      (Fin.cases (motive:=fun _ : Fin (r+1) => Fin (n+n)→ℕ) (top z) (fun q => mid q z) h) (Fin.cast equ i)
    refine ⟨f,fun i j => ?_⟩
    let A := Fin.cast equ i
    let B := Fin.cast equ j
    change (∀ h : Fin (r+1),(Fin.cases (motive:=fun _ : Fin (r+1) => Fin (n+n)→ℕ) (top false) (fun q => mid q false) h) A ≠
      (Fin.cases (motive:=fun _ : Fin (r+1) => Fin (n+n)→ℕ) (top true) (fun q => mid q true) h) B) ↔ j ≤ i
    have eqle : j ≤ i ↔ B≤A := Iff.rfl
    rw [eqle]
    rcases Fin.addCases (m:=n) (n:=n) (motive:=fun t => 
       (∃ s : Fin n, t = s.castAdd n) ∨ ∃ s : Fin n, t = s.natAdd n)
      (fun s => Or.inl ⟨s,rfl⟩) (fun s => Or.inr ⟨s,rfl⟩) A with ⟨i',hi⟩|⟨i',hi⟩ <;>
      rcases Fin.addCases (m:=n) (n:=n) (motive:=fun t => 
        (∃ s : Fin n, t = s.castAdd n) ∨ ∃ s : Fin n, t = s.natAdd n)
        (fun s => Or.inl ⟨s,rfl⟩) (fun s => Or.inr ⟨s,rfl⟩) B with ⟨j',hj⟩|⟨j',hj⟩ <;>
      rw [hi,hj]
    · simp only [Fin.forall_fin_succ,Fin.cases_zero,Fin.cases_succ,top,mid,Fin.addCases_left,
        Bool.false_eq_true,ite_false,ite_true]
      change (0 ≠ 1 ∧ ∀ h, 2*a h false i' ≠ 2*a h true j') ↔ j' ≤ i'
      constructor
      · intro H
        apply (ha i' j').mp
        intro h hv
        exact H.2 h (by rw [hv])
      · intro H
        refine ⟨by decide,fun h e => ?_⟩
        apply (ha i' j').mpr H h
        omega
    · constructor
      · intro H
        have he := H 0
        simp only [Fin.cases_zero,top,Fin.addCases_left,Fin.addCases_right,Bool.false_eq_true,
          ite_false,ite_true,ne_eq,not_true_eq_false] at he
      · intro h
        change n + j'.val ≤ i'.val at h
        omega
    · constructor
      · intro _
        change j'.val ≤ n + i'.val
        omega
      · intro _ h
        induction h using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero,top,Fin.addCases_left,Fin.addCases_right,Bool.false_eq_true,
            ite_false,ite_true]
          decide
        | succ h =>
          simp only [Fin.cases_succ,mid,Fin.addCases_left,Fin.addCases_right]
          omega
    · simp only [Fin.forall_fin_succ,Fin.cases_zero,Fin.cases_succ,top,mid,Fin.addCases_right,
        Bool.false_eq_true,ite_false,ite_true]
      change (2 ≠ 0 ∧ ∀ h, 2*a h false i'+1 ≠ 2*a h true j'+1) ↔ n+j'.val ≤ n+i'.val
      constructor
      · intro H
        have hj : j' ≤ i' := (ha i' j').mp (fun h hv => H.2 h (by rw [hv]))
        exact Nat.add_le_add_left hj n
      · intro H
        have hj : j' ≤ i' := Nat.le_of_add_le_add_left H
        refine ⟨by decide,fun h he => ?_⟩
        apply (ha i' j').mpr hj h
        omega

private theorem analytic_forbiddenExcision {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {r : ℕ}
    (F : Setoid X) (E : Fin r → Setoid X) (hF : AnalyticSet (graphOf F))
    (hE : ∀ h, MeasurableSet (graphOf (E h))) :
    AnalyticSet (forbiddenExcision F E) := by
  have e : forbiddenExcision F E = graphOf F ∩ (⋂ h, (graphOf (E h))ᶜ) := by
    ext z
    simp [forbiddenExcision,graphOf]
  rw [e]
  exact analytic_inter hF (MeasurableSet.iInter (fun h => (hE h).compl)).analyticSet

/-- The upper side of the original corollary, with the literal uniform
repair theorem's physical extremizer semantics. -/
theorem printed_forbidden_equivalence_excision_upper {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {r : ℕ}
    (F : Setoid X) (E : Fin r → Setoid X) (hF : AnalyticSet (graphOf F))
    (hE : ∀ h, MeasurableSet (graphOf (E h))) (hNe : (forbiddenExcision F E).Nonempty) :
    physicalRepairDepth (forbiddenExcision F E) ≤ ((2^r-1 : ℕ) : ℝ≥0∞) ∧
      HasUniformSharpRepairFactor (forbiddenExcision F E) (((2^(r+1)-1 : ℕ) : ℝ≥0∞)) := by
  have hd := excision_depth_upper F E
  refine ⟨hd,?_⟩
  apply ((printed_sharp_repair_bound _ (analytic_forbiddenExcision F E hF hE) hNe).1 _
    (ENNReal.natCast_ne_top _)).2
  have eq : (2:ℝ≥0∞)*(((2^r-1 : ℕ) : ℝ≥0∞))+1 = (((2^(r+1)-1 : ℕ) : ℝ≥0∞)) := by
    have h : 0<(2:ℕ)^r := Nat.pow_pos (by decide)
    have hh : 2*((2:ℕ)^r - 1)+1=2^(r+1)-1 := by rw [pow_succ]; omega
    exact_mod_cast hh
  rw [← eq]
  gcongr

/-- In the exact finite sharpness examples the successful cross table
is the full lower triangle, including every actual backward step. -/
theorem printed_forbidden_equivalence_excision_sharp (r : ℕ) :
    ∃ F : Setoid (Bool × Fin (2^r)), ∃ E : Fin r → Setoid (Bool × Fin (2^r)),
      AnalyticSet (graphOf F) ∧ (∀ h, MeasurableSet (graphOf (E h))) ∧
      (forbiddenExcision F E).Nonempty ∧
      physicalRepairDepth (forbiddenExcision F E) = ((2^r-1 : ℕ) : ℝ≥0∞) ∧
      (∀ L : ℝ≥0∞, L ≠ ∞ →
        (HasUniformSharpRepairFactor (forbiddenExcision F E) L ↔
          (((2^(r+1)-1 : ℕ) : ℝ≥0∞)) ≤ L)) := by
  classical
  let n := 2^r
  have np : 0<n := Nat.pow_pos (by decide)
  obtain ⟨a,ha⟩ := triangular_excision_labels r
  let F : Setoid (Bool × Fin n) := ⊤
  let E (h : Fin r) : Setoid (Bool × Fin n) := Setoid.ker (fun u => a h u.1 u.2)
  have hF : AnalyticSet (graphOf F) := ((Set.to_countable _).measurableSet).analyticSet
  have hE (h : Fin r) : MeasurableSet (graphOf (E h)) := (Set.to_countable _).measurableSet
  have e (i j : Fin n) : ((false,i),(true,j)) ∈ forbiddenExcision F E ↔ j ≤ i := by
    refine ⟨fun h => (ha i j).mp h.2,fun h => ⟨?_ ,(ha i j).mpr h⟩⟩
    trivial
  have hNe : (forbiddenExcision F E).Nonempty := ⟨((false,⟨0,np⟩),(true,⟨0,np⟩)),(e _ _).2 le_rfl⟩
  have hL : physicalRepairDepth (forbiddenExcision F E) = ((2^r-1 : ℕ) : ℝ≥0∞) := by
    refine le_antisymm (excision_depth_upper F E) ?_
    let k := n-1
    have kn : k+1=n := by omega
    let w (i : Fin (k+1)) : (Bool×Fin n) × (Bool×Fin n) :=
      ((false,Fin.cast kn i),(true,Fin.cast kn i))
    let p := List.ofFn w
    have hD (i : Fin (k+1)) : (w i) ∈ forbiddenExcision F E := (e _ _).2 le_rfl
    have hA : IsAlternating (fun x y => (x,y) ∈ forbiddenExcision F E) p := by
      refine ⟨List.ne_nil_of_length_pos (by simp [p]),?_,?_⟩
      · intro z hz
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
        exact hD i
      · intro z hz
        rw [show p=List.ofFn w from rfl,pathBackward_ofFn] at hz
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
        exact (e _ _).2 (by change i.val ≤ i.val+1; omega)
    have hS : IsShortcutFree (fun x y => (x,y) ∈ forbiddenExcision F E) p := by
      rw [isShortcutFree_iff_pairwise,List.pairwise_ofFn]
      intro i j hij h
      have he := (e _ _).mp h
      exact (not_le_of_gt hij) he
    have hv := (physicalRepairDepth_le_iff (forbiddenExcision F E) _).mp
      (le_refl (physicalRepairDepth (forbiddenExcision F E))) p hA hS
    simpa [p,k,n] using hv
  refine ⟨F,E,hF,hE,hNe,hL,?_⟩
  intro L hLf
  have he : (2:ℝ≥0∞)* physicalRepairDepth (forbiddenExcision F E) + 1 =
      (((2^(r+1)-1 : ℕ) : ℝ≥0∞)) := by
    rw [hL]
    have hh : 2*((2:ℕ)^r - 1)+1=2^(r+1)-1 := by
      rw [pow_succ]
      change 2 * (n - 1)+1=n*2-1
      omega
    exact_mod_cast hh
  rw [← he]
  exact (printed_sharp_repair_bound _ (analytic_forbiddenExcision F E hF hE) hNe).1 _ hLf

#print axioms printed_forbidden_equivalence_excision_upper
#print axioms printed_forbidden_equivalence_excision_sharp

end InvariantsUniversality.Transport.Excision
