import IU1581G2ReplayPhysicalExact
import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import IU1581G3ReplaySortedWeakExact
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finsupp

section
set_option autoImplicit false

open scoped BigOperators TensorProduct commutatorElement InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v w

section ActualCells

variable (X : ℕ → Type u) [∀ n, AddCommGroup (X n)]
variable {r : ℕ}

theorem pathCells_disjoint (p q : Block r) (h : p.hi ≠ q.lo)
    (x : IntervalTensor X p.lo.val p.hi.val) (y : IntervalTensor X q.lo.val q.hi.val) :
    pathMul (pathCell X p x) (pathCell X q y) = 0 := by
  funext out
  change (∑ m : Fin (r+1), pathTerm (pathCell X p x) (pathCell X q y) out m) = 0
  apply Finset.sum_eq_zero
  intro m _
  by_cases hm : out.lo < m ∧ m < out.hi
  · by_cases hl : (⟨out.lo,m,hm.1⟩ : Block r) = p
    · have hr : (⟨m,out.hi,hm.2⟩ : Block r) ≠ q := by
        intro he
        exact h ((congrArg Block.hi hl).symm.trans (congrArg Block.lo he))
      simp only [pathTerm, dite_eq_left hm, pathCell_other X hr, intervalConcat_zero_right]
    · simp only [pathTerm, dite_eq_left hm, pathCell_other X hl, intervalConcat_zero_left]
  · simp only [pathTerm, dite_eq_right hm]

/-- In the actual raw ring, matching matrix/path units concatenate their integral tensors.
No incidence or bilinear function is a hypothesis. -/
theorem pathCells_concat {i j k : Fin (r+1)} (hij : i < j) (hjk : j < k)
    (x : IntervalTensor X i.val j.val) (y : IntervalTensor X j.val k.val) :
    pathMul (pathCell X ⟨i,j,hij⟩ x) (pathCell X ⟨j,k,hjk⟩ y) =
      pathCell X ⟨i,k,hij.trans hjk⟩ (intervalConcat X hij.le hjk.le x y) := by
  funext out
  by_cases hout : out = ⟨i,k,hij.trans hjk⟩
  · subst out
    rw [pathCell_here]
    change (∑ m : Fin (r+1), pathTerm (pathCell X ⟨i,j,hij⟩ x)
      (pathCell X ⟨j,k,hjk⟩ y) ⟨i,k,hij.trans hjk⟩ m) = _
    rw [Finset.sum_eq_single j]
    · simp only [pathTerm, dite_eq_left (And.intro hij hjk), pathCell_here]
    · intro m _ hm
      by_cases h : i < m ∧ m < k
      · have hn : (⟨i,m,h.1⟩ : Block r) ≠ ⟨i,j,hij⟩ :=
          fun he => hm (congrArg Block.hi he)
        simp only [pathTerm, dite_eq_left h, pathCell_other X hn, intervalConcat_zero_left]
      · simp only [pathTerm, dite_eq_right h]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  · rw [pathCell_other X hout]
    change (∑ m : Fin (r+1), pathTerm (pathCell X ⟨i,j,hij⟩ x)
      (pathCell X ⟨j,k,hjk⟩ y) out m) = 0
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : out.lo < m ∧ m < out.hi
    · by_cases hl : (⟨out.lo,m,hm.1⟩ : Block r) = ⟨i,j,hij⟩
      · have hn : (⟨m,out.hi,hm.2⟩ : Block r) ≠ ⟨j,k,hjk⟩ := by
          intro he
          have hLo : out.lo = i := congrArg (fun b : Block r => b.lo) hl
          have hHi : out.hi = k := congrArg (fun b : Block r => b.hi) he
          exact hout (block_eq_ends out (⟨i,k,hij.trans hjk⟩ : Block r) hLo hHi)
        simp only [pathTerm, dite_eq_left hm, pathCell_other X hn, intervalConcat_zero_right]
      · simp only [pathTerm, dite_eq_left hm, pathCell_other X hl, intervalConcat_zero_left]
    · simp only [pathTerm, dite_eq_right hm]

end ActualCells

section ActualWord

variable (X : ℕ → Type u) [∀ n, AddCommGroup (X n)]
variable {r : ℕ} (hr : 0 < r) {C : Type v} [AddCommGroup C]
variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)

theorem contractWrite_full (x : IntervalTensor X 0 r) :
    contractWrite X hr (terminalContract X r a) (pathCell X (topSlot hr) x) =
      (0, terminalContract X r a x) := by
  change contractWrite X hr (terminalContract X r a) (topInsert X hr x) = _
  apply Prod.ext
  · apply Subtype.ext
    change eraseTop X hr (topInsert X hr x) = 0
    change topInsert X hr x - topInsert X hr (topRead X hr (topInsert X hr x)) = 0
    rw [topRead_topInsert, sub_self]
  · change terminalContract X r a (topRead X hr (topInsert X hr x)) = _
    rw [topRead_topInsert]

def physicalPrefix {n : ℕ} (hn : n < r) : Block r :=
  ⟨endpoint r 0 (Nat.zero_le r), endpoint r (n+1) hn, Nat.zero_lt_succ n⟩

def edgeTuple (f : ∀ p : Segment 0 r, X p.val) {n : ℕ} (hn : n < r) :
    ∀ p : Segment n (n+1), X p.val :=
  fun p => f ⟨p.val, Nat.zero_le _, Nat.lt_of_lt_of_le p.property.2 hn⟩

def prefixTuple (f : ∀ p : Segment 0 r, X p.val) {n : ℕ} (hn : n < r) :
    ∀ p : Segment 0 (n+1), X p.val :=
  fun p => f ⟨p.val, p.property.1, Nat.lt_of_lt_of_le p.property.2 hn⟩

def rawEdges (f : ∀ p : Segment 0 r, X p.val) (n : ℕ) : RawPath X r :=
  if hn : n < r then pathCell X (physicalEdge hn)
    (PiTensorProduct.tprod ℤ (edgeTuple X f hn)) else 0

def actualEdges (f : ∀ p : Segment 0 r, X p.val) (n : ℕ) :
    Contracted (C:=C) X hr :=
  contractWrite X hr (terminalContract X r a) (rawEdges X f n)

theorem actualEdges_adjacent (f : ∀ p : Segment 0 r, X p.val) :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) :=
      contractedRing X hr (terminalContract X r a)
    AdjacentOnly (actualEdges X hr a f) := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  dsimp only
  intro i j h
  change contractedMul X hr (terminalContract X r a) _ _ = _
  unfold actualEdges
  rw [contractWrite_pathMul]
  have rawOn (n : ℕ) (hn : n < r) : rawEdges X f n =
      pathCell X (physicalEdge hn) (PiTensorProduct.tprod ℤ (edgeTuple X f hn)) := by
    unfold rawEdges
    exact dite_eq_left hn
  have rawOff (n : ℕ) (hn : ¬ n < r) : rawEdges X f n = 0 := by
    unfold rawEdges
    exact dite_eq_right hn
  by_cases hi : i < r
  · by_cases hj : j < r
    · rw [rawOn i hi, rawOn j hj]
      have hn : (physicalEdge hi).hi ≠ (physicalEdge hj).lo :=
        fun he => h (congrArg Fin.val he).symm
      rw [pathCells_disjoint X _ _ hn, map_zero]
    · rw [rawOff j hj, pathMul_zero_right, map_zero]
  · rw [rawOff i hi, pathMul_zero_left, map_zero]

theorem concat_prefix_edge (f : ∀ p : Segment 0 r, X p.val) {n : ℕ}
    (hs : n+1 < r) :
    intervalConcat X (i:=0) (j:=n+1) (k:=n+2) (Nat.zero_le _) (Nat.le_succ _)
      (PiTensorProduct.tprod ℤ (prefixTuple X f (Nat.lt_trans (Nat.lt_succ_self n) hs)))
      (PiTensorProduct.tprod ℤ (edgeTuple X f hs)) =
      PiTensorProduct.tprod ℤ (prefixTuple X f hs) := by
  rw [intervalConcat_tprod]
  apply congrArg (PiTensorProduct.tprod ℤ)
  funext p
  by_cases hp : p.val < n+1
  · simp only [dite_eq_left hp, prefixTuple]
  · simp only [dite_eq_right hp, edgeTuple, prefixTuple]

/-- At every genuine physical intermediate depth the word reads the actual initial pure tensor. -/
theorem actualEdges_prefix (f : ∀ p : Segment 0 r, X p.val) (n : ℕ) (hn : n < r) :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) :=
      contractedRing X hr (terminalContract X r a)
    pathProd (actualEdges X hr a f) n =
      contractWrite X hr (terminalContract X r a)
        (pathCell X (physicalPrefix hn) (PiTensorProduct.tprod ℤ (prefixTuple X f hn))) := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  induction n with
  | zero =>
      change contractWrite X hr (terminalContract X r a) (rawEdges X f 0) = _
      have hraw : rawEdges X f 0 =
          pathCell X (physicalEdge hn) (PiTensorProduct.tprod ℤ (edgeTuple X f hn)) := by
        unfold rawEdges
        exact dite_eq_left hn
      have hsame :
          pathCell X (physicalEdge hn) (PiTensorProduct.tprod ℤ (edgeTuple X f hn)) =
          pathCell X (physicalPrefix hn) (PiTensorProduct.tprod ℤ (prefixTuple X f hn)) := rfl
      exact congrArg (fun z : RawPath X r =>
        contractWrite X hr (terminalContract X r a) z) (hraw.trans hsame)
  | succ n ih =>
      have hprev : n < r := Nat.lt_trans (Nat.lt_succ_self n) hn
      change contractedMul X hr (terminalContract X r a) (pathProd (actualEdges X hr a f) n)
        (actualEdges X hr a f (n+1)) = _
      rw [ih hprev, actualEdges, contractWrite_pathMul, rawEdges, dite_eq_left hn]
      let i : Fin (r+1) := endpoint r 0 (Nat.zero_le r)
      let j : Fin (r+1) := endpoint r (n+1) hprev
      let k : Fin (r+1) := endpoint r (n+2) hn
      have hij : i < j := Nat.zero_lt_succ n
      have hjk : j < k := Nat.lt_succ_self (n+1)
      have hblock :
          pathMul (pathCell X (physicalPrefix hprev)
              (PiTensorProduct.tprod ℤ (prefixTuple X f hprev)))
            (pathCell X (physicalEdge hn) (PiTensorProduct.tprod ℤ (edgeTuple X f hn))) =
            pathCell X (physicalPrefix hn)
              (intervalConcat X (i:=0) (j:=n+1) (k:=n+2) (Nat.zero_le _) (Nat.le_succ _)
                (PiTensorProduct.tprod ℤ (prefixTuple X f hprev))
                (PiTensorProduct.tprod ℤ (edgeTuple X f hn))) :=
        pathCells_concat X (r:=r) (i:=i) (j:=j) (k:=k) hij hjk
          (PiTensorProduct.tprod ℤ (prefixTuple X f hprev))
          (PiTensorProduct.tprod ℤ (edgeTuple X f hn))
      have hconcat := congrArg
        (fun t : IntervalTensor X 0 (n+2) => pathCell X (physicalPrefix hn) t)
        (concat_prefix_edge X f hn)
      exact congrArg (fun z : RawPath X r =>
        contractWrite X hr (terminalContract X r a) z) (hblock.trans hconcat)

theorem actualEdges_full (f : ∀ p : Segment 0 r, X p.val) :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) :=
      contractedRing X hr (terminalContract X r a)
    pathProd (actualEdges X hr a f) (r-1) = (0, a f) := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have hn : n < n+1 := Nat.lt_succ_self n
  change pathProd (actualEdges X hr a f) n = (0,a f)
  rw [actualEdges_prefix X hr a f n hn]
  change contractWrite X hr (terminalContract X (n+1) a)
    (pathCell X (topSlot hr) (PiTensorProduct.tprod ℤ f)) = _
  have hwrite :
      contractWrite X hr (terminalContract X (n+1) a)
        (pathCell X (topSlot hr) (PiTensorProduct.tprod ℤ f)) =
          ((0, terminalContract X (n+1) a (PiTensorProduct.tprod ℤ f)) :
            Contracted (C:=C) X hr) :=
    contractWrite_full X hr a (PiTensorProduct.tprod ℤ f)
  exact hwrite.trans
    (congrArg (fun z : C => ((0,z) : Contracted (C:=C) X hr))
      (terminalContract_reads X (n+1) a f))

end ActualWord

end InvariantsUniversality.LastLayer1581
end

section
set_option autoImplicit false

open scoped commutatorElement InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v w

theorem leftWord_lowerCentral {G : Type w} [Group G] (f : ℕ → G) (n : ℕ) :
    leftWord f n ∈ lower G n := by
  induction n with
  | zero => simp [leftWord]
  | succ n ih =>
      rw [leftWord, lower_succ]
      exact Subgroup.commutator_mem_commutator ih (Subgroup.mem_top (f (n+1)))

theorem squarePathUnit_coordinate {A : Type w} [NonUnitalRing A] (x : A) (h : x*x = 0) :
    coordinate (squarePathUnit x h) = x := by
  change (1 + (x : U A)).snd = x
  rw [Unitization.snd_add, Unitization.snd_one, Unitization.snd_inr, zero_add]

section IntegralPathWordWitness

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)]
variable {C : Type v} [AddCommGroup C] {r : ℕ} (hr : 0 < r)
variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)

/-- The signed word of the true successive one-edge units has only the terminal coordinate. -/
theorem actualTensorEdgeWord_coordinate (f : ∀ p : Segment 0 r, X p.val) :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) :=
      contractedRing X hr (terminalContract X r a)
    coordinate (leftWord (fun n => squarePathUnit (actualEdges X hr a f n)
      (adjacentOnly_square (actualEdges_adjacent X hr a f) n)) (r-1)) = (0, a f) := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  have e := onePlus_nested_path (actualEdges_adjacent X hr a f) (r-1)
  exact (congrArg coordinate e).trans
    ((squarePathUnit_coordinate _ _).trans (actualEdges_full X hr a f))

/-- A nonzero tensor value witnesses exact class r in the actual constructed group, not just a
nonzero coordinate of a chosen proxy for the group. -/
theorem actualIntegralTensor_nonzero_exact_class (f : ∀ p : Segment 0 r, X p.val)
    (h : a f ≠ 0) :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) :=
      contractedRing X hr (terminalContract X r a)
    lower (OnePlus (Contracted (C:=C) X hr)) r = ⊥ ∧
    lower (OnePlus (Contracted (C:=C) X hr)) (r-1) ≠ ⊥ := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  refine ⟨actualPathGroup_class_at_most X hr (terminalContract X r a), ?_⟩
  intro hz
  let units := fun i => squarePathUnit (actualEdges X hr a f i)
    (adjacentOnly_square (actualEdges_adjacent X hr a f) i)
  have hw := leftWord_lowerCentral units (r-1)
  rw [hz] at hw
  have he : leftWord units (r-1) = 1 := Subgroup.mem_bot.mp hw
  have hc : coordinate (leftWord units (r-1)) = (0, a f) :=
    actualTensorEdgeWord_coordinate X hr a f
  have hzero : coordinate (leftWord units (r-1)) = 0 :=
    (congrArg coordinate he).trans coordinate_one
  exact h (congrArg Prod.snd (hc.symm.trans hzero))

end IntegralPathWordWitness


end InvariantsUniversality.LastLayer1581
end
end
end

set_option autoImplicit false

open scoped BigOperators TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

def physicalOfFin {r : ℕ} (i : Fin r) : Segment 0 r := ⟨i.val,Nat.zero_le _,i.isLt⟩

def finOfPhysical {r : ℕ} (p : Segment 0 r) : Fin r := ⟨p.val,p.property.2⟩

section OriginalIntegralColor

attribute [local instance] fullSegmentFintype

section LiteralColorExtension

variable (L : Type u) {r : ℕ}

private def finiteLabelSelector (p : Segment 0 r → L) :
    MultilinearMap ℤ (fun _ : Segment 0 r => L →₀ ℤ) ℤ :=
  (directTensorWordCoeff L p).compMultilinearMap (PiTensorProduct.tprod ℤ)

private def finiteLabelCoefficientsFun (f : Segment 0 r → L →₀ ℤ) :
    (Segment 0 r → L) →₀ ℤ := by
  classical
  refine Finsupp.onFinset (Fintype.piFinset (fun i => (f i).support))
    (fun p => finiteLabelSelector L p f) ?_
  intro p hp
  rw [Fintype.mem_piFinset]
  intro i
  apply Finsupp.mem_support_iff.mpr
  intro h
  apply hp
  change directTensorWordCoeff L p (PiTensorProduct.tprod ℤ f) = 0
  rw [directTensorWordCoeff_tprod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) h

/-- The coefficient of each label word is the product of its actual scalar
coordinates. The support bound is a finite product of the finitely supported
inputs; the label type is unrestricted. -/
def finiteLabelWordCoefficients :
    MultilinearMap ℤ (fun _ : Segment 0 r => L →₀ ℤ) ((Segment 0 r → L) →₀ ℤ) where
  toFun := finiteLabelCoefficientsFun L
  map_update_add' f i x y := by
    apply Finsupp.ext
    intro p
    simp only [finiteLabelCoefficientsFun,Finsupp.onFinset_apply,Finsupp.add_apply]
    exact (finiteLabelSelector L p).map_update_add f i x y
  map_update_smul' f i c x := by
    apply Finsupp.ext
    intro p
    simp only [finiteLabelCoefficientsFun,Finsupp.onFinset_apply,Finsupp.smul_apply]
    exact (finiteLabelSelector L p).map_update_smul f i c x

theorem finiteLabelWordCoefficients_apply
    (f : Segment 0 r → L →₀ ℤ) (p : Segment 0 r → L) :
    finiteLabelWordCoefficients L f p = ∏ i, f i (p i) := by
  change directTensorWordCoeff L p (PiTensorProduct.tprod ℤ f) = _
  exact directTensorWordCoeff_tprod L p f

theorem finiteLabelWordCoefficients_marks (f : Segment 0 r → L) :
    finiteLabelWordCoefficients L (fun i => colorBasis (f i)) = Finsupp.single f 1 := by
  classical
  apply Finsupp.ext
  intro p
  change directTensorWordCoeff L p
    (PiTensorProduct.tprod ℤ (fun i => Finsupp.single (f i) (1 : ℤ))) = (Finsupp.single f 1) p
  rw [directTensorWordCoeff_single]
  by_cases hp : f = p
  · subst p
    simp
  · rw [ite_eq_right hp,Finsupp.single_eq_of_ne (Ne.symm hp)]

end LiteralColorExtension

/-- Integral extension of an arbitrary label table; its coefficient expansion
uses the already checked actual word coefficient rather than stock tensor
distribution over direct sums. -/
def integralColorTable {L O : Type u} {r : ℕ} (T : (Segment 0 r → L) → O) :
    MultilinearMap ℤ (fun i : Segment 0 r => axesFor L i.val) (O →₀ ℤ) :=
  (Finsupp.linearCombination ℤ (fun p => colorBasis (T p))).compMultilinearMap
    (finiteLabelWordCoefficients L)

theorem integralColorTable_reads {L O : Type u} {r : ℕ}
    (T : (Segment 0 r → L) → O) (x : Segment 0 r → L) :
    integralColorTable T (fun i => colorBasis (x i)) = colorBasis (T x) := by
  rw [integralColorTable,LinearMap.compMultilinearMap_apply,finiteLabelWordCoefficients_marks,
    Finsupp.linearCombination_single,one_smul]

end OriginalIntegralColor

section OriginalPaddedRead

variable {L O : Type u} {r : ℕ} (hr : 0 < r) (T : (Fin r → L) → O)

def paddedTable (w : Segment 0 r → L ⊕ O) : O :=
  match w (physicalOfFin (⟨0,hr⟩ : Fin r)) with
  | .inl base => T (fun i => match w (physicalOfFin i) with
      | .inl x => x
      | .inr _ => base)
  | .inr color => color

theorem paddedTable_left (x : Fin r → L) :
    paddedTable hr T (fun p => Sum.inl (x (finOfPhysical p))) = T x := rfl

theorem paddedTable_probe (color : O) :
    paddedTable hr T (fun _ => Sum.inr color) = color := rfl

theorem integralPaddedTable_left (x : Fin r → L) :
    integralColorTable (paddedTable hr T)
      (fun p : Segment 0 r => colorBasis (Sum.inl (x (finOfPhysical p)))) = colorBasis (T x) := by
  rw [integralColorTable_reads, paddedTable_left]

theorem integralPaddedTable_probe (c : O) :
    integralColorTable (paddedTable hr T)
      (fun _ : Segment 0 r => colorBasis (Sum.inr c)) = colorBasis c := by
  rw [integralColorTable_reads, paddedTable_probe]

theorem integralPaddedTable_probe_nonzero (c : O) :
    integralColorTable (paddedTable hr T)
      (fun _ : Segment 0 r => colorBasis (Sum.inr c)) ≠ 0 := by
  rw [integralPaddedTable_probe]
  exact colorBasis_ne_zero c

theorem integralPaddedTable_probe_injective :
    Function.Injective (fun c : O => integralColorTable (paddedTable hr T)
      (fun _ : Segment 0 r => colorBasis (Sum.inr c))) := by
  intro c d h
  have h' :
      integralColorTable (paddedTable hr T)
          (fun _ : Segment 0 r => colorBasis (Sum.inr c : L ⊕ O)) =
        integralColorTable (paddedTable hr T)
          (fun _ : Segment 0 r => colorBasis (Sum.inr d : L ⊕ O)) := h
  exact colorBasis_injective ((integralPaddedTable_probe hr T c).symm.trans
    (h'.trans (integralPaddedTable_probe hr T d)))

end OriginalPaddedRead


end InvariantsUniversality.LastLayer1581

end

section
set_option autoImplicit false

open scoped TensorProduct commutatorElement InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v w

section PhysicalOneEdgeMark

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)]
variable {C : Type v} [AddCommGroup C] {r : ℕ} (hr : 0 < r)
variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)

abbrev FreeMark := Σ i : Segment 0 r, X i.val

def fillMark (s : FreeMark X (r:=r)) (p : Segment 0 r) : X p.val :=
  if h : s.1.val = p.val then slotCast X h s.2 else 0

theorem fillMark_self (s : FreeMark X (r:=r)) : fillMark X s s.1 = s.2 := by
  exact dite_eq_left rfl

theorem actualEdges_read_agreement (f g : ∀ p : Segment 0 r, X p.val)
    (q : Segment 0 r) (hfg : f q = g q) :
    actualEdges X hr a f q.val = actualEdges X hr a g q.val := by
  let hn : q.val < r := q.property.2
  have hEdge : edgeTuple X f hn = edgeTuple X g hn := by
    funext p
    have hLo : q.val ≤ p.val := p.property.1
    have hHi : p.val < q.val + 1 := p.property.2
    have hVal : p.val = q.val := Nat.eq_of_le_of_lt_succ hLo hHi
    let z : Segment 0 r := ⟨p.val, Nat.zero_le _, Nat.lt_of_lt_of_le p.property.2 hn⟩
    have hz : z = q := Subtype.ext hVal
    change f z = g z
    exact Eq.mp (congrArg (fun t : Segment 0 r => f t = g t) hz.symm) hfg
  have hraw (v : ∀ p : Segment 0 r, X p.val) :
      rawEdges X v q.val = pathCell X (physicalEdge hn)
        (PiTensorProduct.tprod ℤ (edgeTuple X v hn)) := by
    unfold rawEdges
    exact dite_eq_left hn
  have hCell := congrArg (fun t : (p : Segment q.val (q.val+1)) → X p.val =>
    pathCell X (physicalEdge hn) (PiTensorProduct.tprod ℤ t)) hEdge
  exact congrArg (fun z : RawPath X r => contractWrite X hr (terminalContract X r a) z)
    ((hraw f).trans (hCell.trans (hraw g).symm))

def actualFreeMarks :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
    FreeMark X (r:=r) → OnePlus (Contracted (C:=C) X hr) := by
  letI : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  dsimp only
  intro s
  exact squarePathUnit (actualEdges X hr a (fillMark X s) s.1.val)
    (adjacentOnly_square (actualEdges_adjacent X hr a (fillMark X s)) s.1.val)

/-- Only the original marked coordinate of a physical one-edge generator matters. -/
theorem actualFreeMark_reads_axis (f : ∀ p : Segment 0 r, X p.val) (q : Segment 0 r) :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) :=
      contractedRing X hr (terminalContract X r a)
    actualFreeMarks X hr a ⟨q, f q⟩ =
      squarePathUnit (actualEdges X hr a f q.val)
        (adjacentOnly_square (actualEdges_adjacent X hr a f) q.val) := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  have hFill := adjacentOnly_square (actualEdges_adjacent X hr a (fillMark X ⟨q,f q⟩)) q.val
  have hRaw := adjacentOnly_square (actualEdges_adjacent X hr a f) q.val
  change squarePathUnit (actualEdges X hr a (fillMark X ⟨q,f q⟩) q.val) hFill =
    squarePathUnit (actualEdges X hr a f q.val) hRaw
  exact (squarePathUnit_eq_iff hFill hRaw).mpr
    (actualEdges_read_agreement X hr a (fillMark X ⟨q,f q⟩) f q (fillMark_self X ⟨q,f q⟩))

theorem actualEdgeUnit_eq_one_of_outside (f : ∀ p : Segment 0 r, X p.val) (n : ℕ)
    (hn : ¬ n < r) :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) :=
      contractedRing X hr (terminalContract X r a)
    squarePathUnit (actualEdges X hr a f n)
      (adjacentOnly_square (actualEdges_adjacent X hr a f) n) = 1 := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  apply (coordinate_eq_zero_iff _).mp
  rw [squarePathUnit_coordinate]
  unfold actualEdges
  rw [rawEdges,dite_eq_right hn,map_zero]

end PhysicalOneEdgeMark


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section
namespace InvariantsUniversality.LastLayer1581

universe u v

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)]
variable {C : Type v} [AddCommGroup C] {r : ℕ} (hr : 0 < r)
variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)

/-- The literal finite-indexed mark, extended by identity outside the interval, is
the same actual square path unit as the raw edge. This uses the true slot cast. -/
theorem actualPhysicalMarkedEdge_eq_rawEdgeUnit (f : ∀ p : Segment 0 r, X p.val) (n : ℕ) :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) :=
      contractedRing X hr (terminalContract X r a)
    (if hn : n < r then
      let q := physicalOfFin (⟨n,hn⟩ : Fin r)
      actualFreeMarks X hr a ⟨q,f q⟩
    else 1) =
      squarePathUnit (actualEdges X hr a f n)
        (adjacentOnly_square (actualEdges_adjacent X hr a f) n) := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  dsimp only
  by_cases hn : n < r
  · rw [dite_eq_left hn]
    exact actualFreeMark_reads_axis X hr a f (physicalOfFin (⟨n,hn⟩ : Fin r))
  · rw [dite_eq_right hn]
    exact (actualEdgeUnit_eq_one_of_outside X hr a f n hn).symm

/-- The same literal ordered marked word is the raw physical-edge word.
The padded tag proof is the specialization to a constant right-tag basis tuple. -/
theorem actualPhysicalMarkedWord_eq_rawEdgeWord (f : ∀ p : Segment 0 r, X p.val) :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) :=
      contractedRing X hr (terminalContract X r a)
    leftWord (fun n => if hn : n < r then
      let q := physicalOfFin (⟨n,hn⟩ : Fin r)
      actualFreeMarks X hr a ⟨q,f q⟩
    else 1) (r-1) =
    leftWord (fun n => squarePathUnit (actualEdges X hr a f n)
      (adjacentOnly_square (actualEdges_adjacent X hr a f) n)) (r-1) := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  exact congrArg
    (fun g : ℕ → OnePlus (Contracted (C:=C) X hr) => leftWord g (r-1))
    (funext (actualPhysicalMarkedEdge_eq_rawEdgeUnit X hr a f))


end InvariantsUniversality.LastLayer1581
end
end

section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure BoundedGroup (b : Cardinal.{u}) where
  verts : Set b.ord.ToType
  group : Group verts

def BoundedGroup.receives {a b : Cardinal.{u}} (G : BoundedGroup a) (H : BoundedGroup b) : Prop :=
  letI := G.group
  letI := H.group
  ∃ f : G.verts →* H.verts, Function.Injective f

section Normalization
variable {G : Type u} [Group G] {b : Cardinal.{u}} (h : Cardinal.mk G ≤ b)

def normalGroup (G : Type u) [Group G] {b : Cardinal.{u}} (h : Cardinal.mk G ≤ b) : BoundedGroup b :=
  let f : G ↪ b.ord.ToType := Classical.choice
    ((Cardinal.le_def _ _).mp (h.trans_eq (Cardinal.mk_ord_toType b).symm))
  ⟨Set.range f,(Equiv.ofInjective f f.injective).symm.group⟩

def normalGroupIso :
    letI := (normalGroup G h).group
    G ≃* (normalGroup G h).verts :=
  let f : G ↪ b.ord.ToType := Classical.choice
    ((Cardinal.le_def _ _).mp (h.trans_eq (Cardinal.mk_ord_toType b).symm))
  let e := Equiv.ofInjective f f.injective
  letI := e.symm.group
  e.symm.mulEquiv.symm

end Normalization
end
end IU.Root.Ch17.JointGroups
end

section
set_option autoImplicit false

open scoped Cardinal TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root.Ch17.JointGroups IU.Root.Packing

universe u

def orderedRead {r : ℕ} {G : Type u} [Group G] (j : Fin r → G) : G :=
  leftWord (fun n => if hn : n < r then j ⟨n,hn⟩ else 1) (r-1)

theorem orderedRead_natural {r : ℕ} {G H : Type u} [Group G] [Group H]
    (e : G →* H) (j : Fin r → G) : e (orderedRead j) = orderedRead (fun i => e (j i)) := by
  unfold orderedRead
  rw [leftWord_map]
  congr 1
  funext n
  by_cases hn : n < r <;> simp [hn]

/-- A word presentation of one actual set-table, including an injective output for all
colors, even colors that never appear in the original table. -/
structure ActualWordTable {L O : Type u} {r : ℕ} (T : (Fin r → L) → O)
    (G : Type u) [Group G] where
  mark : Fin r → L → G
  readColor : O ↪ G
  reads : ∀ x, orderedRead (fun i => mark i (x i)) = readColor (T x)

section HostRecovery

variable {a b : Cardinal.{u}} (H : BoundedGroup b)
local instance hostGroup : Group H.verts := H.group

def lastLayerHostDecode (s : Slot b) : H.verts :=
  letI : Nonempty H.verts := ⟨1⟩
  Function.invFun Subtype.val s

theorem lastLayerHostDecode_val (x : H.verts) : lastLayerHostDecode H x.val = x := by
  let _ : Nonempty H.verts := ⟨1⟩
  exact Function.leftInverse_invFun Subtype.val_injective x

/-- This host-side decoder depends only on the arbitrary group, not the painted guest. -/
def lastLayerHostArray (r : ℕ) : Array r b (Slot b) :=
  fun l => (orderedRead (fun i => lastLayerHostDecode H (l i))).val

theorem lastLayerHostArray_recovers {r : ℕ} {G : Type u} [Group G]
    (T : Array r a (Slot a)) (C : ActualWordTable T G) (e : G →* H.verts)
    (he : Function.Injective e) : WeakArrayReceives T (lastLayerHostArray H r) := by
  let inMap (i : Fin r) (x : Slot a) : Slot b := (e (C.mark i x)).val
  let out : Slot a ↪ Slot b :=
    ⟨fun x => (e (C.readColor x)).val, Subtype.val_injective.comp (he.comp C.readColor.injective)⟩
  refine ⟨inMap,out,fun x => ?_⟩
  change (orderedRead (fun i => lastLayerHostDecode H (inMap i (x i)))).val =
    (e (C.readColor (T x))).val
  simp only [inMap,lastLayerHostDecode_val]
  rw [← orderedRead_natural, C.reads]

theorem lastLayerNormalizedHostArray_recovers {r : ℕ} {G : Type u} [Group G]
    (T : Array r a (Slot a)) (C : ActualWordTable T G) (hG : Cardinal.mk G ≤ a)
    (h : (normalGroup G hG).receives H) : WeakArrayReceives T (lastLayerHostArray H r) := by
  let _ : Group (normalGroup G hG).verts := (normalGroup G hG).group
  obtain ⟨e,he⟩ := h
  exact lastLayerHostArray_recovers H T C (e.comp (normalGroupIso hG).toMonoidHom)
    (he.comp (normalGroupIso hG).injective)

end HostRecovery


end InvariantsUniversality.LastLayer1581
end
end

set_option autoImplicit false

open scoped Cardinal TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v w

section RootRing

variable {L O : Type u} {r : ℕ} (hr : 0 < r)
abbrev PathTableRing := Contracted (C:=O →₀ ℤ) (axesFor L) hr

end RootRing

section PaddedRing

variable {L O : Type u} {r : ℕ} (hr : 0 < r) (T : (Fin r → L) → O)

abbrev PaddedPathRing :=
  PathTableRing (L:=L ⊕ O) (O:=O) hr

@[instance_reducible]
def paddedPathRingInstance : NonUnitalRing (PaddedPathRing (L:=L) (O:=O) hr) :=
  contractedRing (axesFor (L ⊕ O)) hr
    (terminalContract (axesFor (L ⊕ O)) r (integralColorTable (paddedTable hr T)))

end PaddedRing

end InvariantsUniversality.LastLayer1581
end

section
set_option autoImplicit false

open scoped InvariantsUniversality.LastLayer1581.IntegralPathUnitization

namespace InvariantsUniversality.LastLayer1581

theorem coordinate_injective {A : Type*} [NonUnitalRing A] :
    Function.Injective (coordinate (A:=A)) := by
  intro x y h
  apply Subtype.ext
  apply Units.ext
  change unitValue x = unitValue y
  rw [unitValue_eq_one x,unitValue_eq_one y,h]


end InvariantsUniversality.LastLayer1581
end

set_option autoImplicit false

open scoped Cardinal TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root.Ch17.JointGroups IU.Root.Packing

universe u

section Presentation

variable {L O : Type u} {r : ℕ} (hr : 0 < r) (T : (Fin r → L) → O)

def pathColorMark (p : Segment 0 r) (z : L ⊕ O) :
    let _ := paddedPathRingInstance hr T
    OnePlus (PaddedPathRing (L:=L) (O:=O) hr) := by
  letI := paddedPathRingInstance hr T
  exact actualFreeMarks (axesFor (L ⊕ O)) hr (integralColorTable (paddedTable hr T)) ⟨p,colorBasis z⟩

def pathColorWord (w : Segment 0 r → L ⊕ O) :
    let _ := paddedPathRingInstance hr T
    OnePlus (PaddedPathRing (L:=L) (O:=O) hr) := by
  letI := paddedPathRingInstance hr T
  exact orderedRead (fun i => pathColorMark hr T (physicalOfFin i) (w (physicalOfFin i)))

/-- The actual padded word uses the same raw physical edges. Its constant right-tag
instance therefore uses exactly the raw color probe, not an independent marking. -/
theorem pathColorWord_eq_rawEdgeWord (w : Segment 0 r → L ⊕ O) :
    let _ := paddedPathRingInstance hr T
    pathColorWord hr T w =
      leftWord (fun n => squarePathUnit
        (actualEdges (axesFor (L ⊕ O)) hr (integralColorTable (paddedTable hr T))
          (fun i => colorBasis (w i)) n)
        (adjacentOnly_square
          (actualEdges_adjacent (axesFor (L ⊕ O)) hr (integralColorTable (paddedTable hr T))
            (fun i => colorBasis (w i))) n)) (r-1) := by
  let _ := paddedPathRingInstance hr T
  exact actualPhysicalMarkedWord_eq_rawEdgeWord (axesFor (L ⊕ O)) hr
    (integralColorTable (paddedTable hr T)) (fun i => colorBasis (w i))

/-- Read the actual physical marked word without routing it through the free quotient. -/
theorem pathColorWord_coordinate (w : Segment 0 r → L ⊕ O) :
    let _ := paddedPathRingInstance hr T
    coordinate (pathColorWord hr T w) =
      ((0,colorBasis (paddedTable hr T w)) : PaddedPathRing (L:=L) (O:=O) hr) := by
  let _ := paddedPathRingInstance hr T
  have hw := pathColorWord_eq_rawEdgeWord hr T w
  have hc := actualTensorEdgeWord_coordinate (axesFor (L ⊕ O)) hr
    (integralColorTable (paddedTable hr T)) (fun i => colorBasis (w i))
  exact (congrArg coordinate hw).trans (hc.trans
    (congrArg (fun z : O →₀ ℤ => ((0,z) : PaddedPathRing (L:=L) (O:=O) hr))
      (integralColorTable_reads (paddedTable hr T) w)))

theorem pathColorWord_reads (x y : Segment 0 r → L ⊕ O) :
    pathColorWord hr T x = pathColorWord hr T y ↔ paddedTable hr T x = paddedTable hr T y := by
  let _ := paddedPathRingInstance hr T
  have hv (w : Segment 0 r → L ⊕ O) :
      coordinate (pathColorWord hr T w) =
        (0,colorBasis (paddedTable hr T w)) :=
    pathColorWord_coordinate hr T w
  constructor
  · intro H
    apply colorBasis_injective
    have e := congrArg coordinate H
    rw [hv x,hv y] at e
    exact congrArg Prod.snd e
  · intro H
    apply coordinate_injective
    rw [hv x,hv y,H]

def pathWordPresentation :
    let _ := paddedPathRingInstance hr T
    ActualWordTable T (OnePlus (PaddedPathRing (L:=L) (O:=O) hr)) := by
  letI := paddedPathRingInstance hr T
  refine { mark := fun i z => pathColorMark hr T (physicalOfFin i) (.inl z)
           readColor := ⟨fun color => pathColorWord hr T (fun _ => Sum.inr color),?_⟩
           reads := ?_ }
  · intro c d h
    exact (pathColorWord_reads hr T (fun _ => Sum.inr c) (fun _ => Sum.inr d)).mp h
  · intro x
    change pathColorWord hr T (fun p => Sum.inl (x (finOfPhysical p))) =
      pathColorWord hr T (fun _ => Sum.inr (T x))
    rw [pathColorWord_reads,paddedTable_left,paddedTable_probe]

end Presentation


end InvariantsUniversality.LastLayer1581
end

set_option autoImplicit false

open scoped Cardinal BigOperators TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

theorem mk_finite_dependent_product_le {I : Type} [Fintype I] (V : I → Type u)
    {k : Cardinal.{u}} (hk : ℵ₀ ≤ k) (hV : ∀ i, Cardinal.mk (V i) ≤ k) :
    Cardinal.mk (∀ i, V i) ≤ k := by
  classical
  have H (i : I) : Nonempty (V i ↪ k.out) :=
    (Cardinal.le_def _ _).mp ((hV i).trans_eq (Cardinal.mk_out k).symm)
  let e (i : I) : V i ↪ k.out := (H i).some
  let iFin := Fintype.equivFin I
  let p (x : ∀ i, V i) (j : Fin (Fintype.card I)) : k.out :=
    e (iFin.symm j) (x (iFin.symm j))
  have hp : Function.Injective p := by
    intro x y h
    funext i
    apply (e i).injective
    have h' := congrFun h (iFin i)
    have hidx : iFin.symm (iFin i) = i := iFin.symm_apply_apply i
    change e (iFin.symm (iFin i)) (x (iFin.symm (iFin i))) =
      e (iFin.symm (iFin i)) (y (iFin.symm (iFin i))) at h'
    exact Eq.mp (congrArg (fun j : I => e j (x j) = e j (y j)) hidx) h'
  apply (Cardinal.mk_le_of_injective hp).trans
  rw [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_out, Cardinal.lift_mk_fin]
  exact Cardinal.power_nat_le hk

def evaluateTensorList {I : Type} (V : I → Type u) [∀ i, AddCommGroup (V i)] :
    List (ℤ × (∀ i, V i)) → (⨂[ℤ] i, V i) :=
  fun l => (l.map (fun p => p.1 • PiTensorProduct.tprod ℤ p.2)).sum

theorem evaluateTensorList_surjective {I : Type} (V : I → Type u) [∀ i, AddCommGroup (V i)] :
    Function.Surjective (evaluateTensorList V) := by
  intro z
  induction z using PiTensorProduct.induction_on with
  | smul_tprod m x => exact ⟨[(m,x)],by simp [evaluateTensorList]⟩
  | add x y hx hy =>
      obtain ⟨lx,hlx⟩ := hx
      obtain ⟨ly,hly⟩ := hy
      exact ⟨lx ++ ly, by
        change ((lx ++ ly).map (fun p : ℤ × (∀ i, V i) =>
          p.1 • PiTensorProduct.tprod ℤ p.2)).sum = x + y
        rw [List.map_append,List.sum_append]
        exact congrArg₂ (· + ·) hlx hly⟩

/-- Holds for arbitrary infinite k without using the hypotheses k^ω=k or regularity. -/
theorem mk_integral_finite_tensor_le {I : Type} [Fintype I] (V : I → Type u)
    [∀ i, AddCommGroup (V i)] {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    (hV : ∀ i, Cardinal.mk (V i) ≤ k) : Cardinal.mk (⨂[ℤ] i, V i) ≤ k := by
  have hP := mk_finite_dependent_product_le V hk hV
  have hP' : Cardinal.mk (ℤ × (∀ i, V i)) ≤ k := by
    rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_int,Cardinal.lift_aleph0]
    exact Cardinal.mul_le_of_le hk hk hP
  exact (Cardinal.mk_le_of_surjective (evaluateTensorList_surjective V)).trans
    ((Cardinal.mk_list_le_max _).trans (max_le hk hP'))

section PathSizes

variable (X : ℕ → Type u) [∀ n, AddCommGroup (X n)]
variable {r : ℕ} (hr : 0 < r)

theorem mk_interval_tensor_le (i j : ℕ) {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    (hX : ∀ n, Cardinal.mk (X n) ≤ k) : Cardinal.mk (IntervalTensor X i j) ≤ k := by
  let _ : Finite (Segment i j) :=
    Finite.of_injective (fun p : Segment i j => (⟨p.val,p.property.2⟩ : Fin j))
      (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  let _ : Fintype (Segment i j) := Fintype.ofFinite _
  exact mk_integral_finite_tensor_le _ hk (fun p => hX p.val)

theorem mk_rawPath_le {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    (hX : ∀ n, Cardinal.mk (X n) ≤ k) : Cardinal.mk (RawPath X r) ≤ k := by
  let _ : Finite (Block r) :=
    Finite.of_injective (fun p : Block r => (p.lo,p.hi))
      (fun p q h => block_eq_ends p q (congrArg Prod.fst h) (congrArg Prod.snd h))
  let _ : Fintype (Block r) := Fintype.ofFinite _
  exact mk_finite_dependent_product_le _ hk (fun p => mk_interval_tensor_le X _ _ hk hX)

variable {C : Type u} [AddCommGroup C]

omit [AddCommGroup C] in
theorem mk_contracted_le {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    (hX : ∀ n, Cardinal.mk (X n) ≤ k) (hC : Cardinal.mk C ≤ k) :
    Cardinal.mk (Contracted (C:=C) X hr) ≤ k := by
  have h : Cardinal.mk (Proper X hr) ≤ k :=
    (Cardinal.mk_subtype_le _).trans (mk_rawPath_le X hk hX)
  simp only [Cardinal.mk_prod,Cardinal.lift_id]
  exact Cardinal.mul_le_of_le hk h hC

theorem mk_actualPathGroup_le (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)
    {k : Cardinal.{u}} (hk : ℵ₀ ≤ k) (hX : ∀ n, Cardinal.mk (X n) ≤ k)
    (hC : Cardinal.mk C ≤ k) :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
    Cardinal.mk (OnePlus (Contracted (C:=C) X hr)) ≤ k := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  let hn := actualPathCoordinate_nil X hr (terminalContract X r a)
  let e := Equiv.ofBijective (fun x => onePlusOfNil x (hn x)) (onePlusOfNil_bijective hn)
  exact (Cardinal.mk_congr e.symm).trans_le (mk_contracted_le X hr hk hX hC)

end PathSizes

theorem mk_integralColorBasis_le {L : Type u} [Nonempty L] {k : Cardinal.{u}}
    (hk : ℵ₀ ≤ k) (hL : Cardinal.mk L ≤ k) : Cardinal.mk (L →₀ ℤ) ≤ k := by
  rw [Cardinal.mk_finsupp_lift_of_infinite' L ℤ,Cardinal.lift_uzero,
    Cardinal.mk_int,Cardinal.lift_aleph0]
  exact max_le hL hk

end InvariantsUniversality.LastLayer1581
end

set_option autoImplicit false

open scoped Cardinal TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Ch17.JointGroups

universe u

def BoundedGroup.hasPrintedFreeLastLayer {k : Cardinal.{u}} (G : BoundedGroup k)
    (r : ℕ) (exactClass : Bool) : Prop :=
  letI := G.group
  ∃ (I : Type u) (N : Subgroup (FreeNil I r)), N ≤ lastLayer I r ∧
    ∃ hN : N.Normal, letI := hN
      Nonempty ((FreeNil I r ⧸ N) ≃* G.verts) ∧
      (exactClass = true → lower (FreeNil I r ⧸ N) (r-1) ≠ ⊥)

/-- Only the factors on 0,...,r-1 enter these data. The natural-indexed convention packages
literal interval tensors; the unused factors have no effect on any group operation. -/
structure IntegralPathDatum (r : ℕ) where
  axis : ℕ → Type u
  axisGroup : ∀ i, AddCommGroup (axis i)
  out : Type u
  outGroup : AddCommGroup out
  tensor : letI := axisGroup
           letI := outGroup
           MultilinearMap ℤ (fun i : Segment 0 r => axis i.val) out

abbrev IntegralPathDatum.carrier {r : ℕ} (D : IntegralPathDatum.{u} r) (hr : 0 < r) :=
  letI := D.axisGroup
  letI := D.outGroup
  Contracted (C:=D.out) D.axis hr

@[instance_reducible]
def IntegralPathDatum.ring {r : ℕ} (D : IntegralPathDatum.{u} r) (hr : 0 < r) :
    NonUnitalRing (D.carrier hr) := by
  letI := D.axisGroup
  letI := D.outGroup
  exact contractedRing D.axis hr (terminalContract D.axis r D.tensor)

def BoundedGroup.hasPrintedPath {k : Cardinal.{u}} (G : BoundedGroup k)
    {r : ℕ} (hr : 0 < r) (exactClass : Bool) : Prop :=
  letI := G.group
  ∃ D : IntegralPathDatum.{u} r,
    letI := D.ring hr
    Nonempty (OnePlus (D.carrier hr) ≃* G.verts) ∧
      (exactClass = true → lower (OnePlus (D.carrier hr)) (r-1) ≠ ⊥)

abbrev FreeClassCode (r : ℕ) (exactClass : Bool) (k : Cardinal.{u}) :=
  {G : BoundedGroup k //
    _root_.InvariantsUniversality.LastLayer1581.BoundedGroup.hasPrintedFreeLastLayer G r exactClass}

abbrev PathClassCode {r : ℕ} (hr : 0 < r) (exactClass : Bool) (k : Cardinal.{u}) :=
  {G : BoundedGroup k //
    _root_.InvariantsUniversality.LastLayer1581.BoundedGroup.hasPrintedPath G hr exactClass}

def actualFreeExternalCover (r : ℕ) (exactClass : Bool) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : FreeClassCode r exactClass a) (H : BoundedGroup b) => G.val.receives H) q

def actualPathExternalCover {r : ℕ} (hr : 0 < r) (exactClass : Bool)
    (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : PathClassCode hr exactClass a) (H : BoundedGroup b) => G.val.receives H) q

def actualFreeInternalCover (r : ℕ) (exactClass : Bool) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : FreeClassCode r exactClass a) (H : FreeClassCode r exactClass b) =>
    G.val.receives H.val) q

def actualPathInternalCover {r : ℕ} (hr : 0 < r) (exactClass : Bool)
    (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : PathClassCode hr exactClass a) (H : PathClassCode hr exactClass b) =>
    G.val.receives H.val) q

end InvariantsUniversality.LastLayer1581
end

set_option autoImplicit false

open scoped Cardinal

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root.Packing

universe u v w

variable {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)

include ha in
theorem slot_sum_size : Cardinal.mk (Slot a ⊕ Slot a) ≤ a := by
  simp only [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact (Cardinal.add_eq_self ha).le

end InvariantsUniversality.LastLayer1581
end

set_option autoImplicit false

open scoped Cardinal TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v w

variable {L O : Type u} {r : ℕ} (hr : 0 < r) (T : (Segment 0 r → L) → O)

theorem mk_pathTableGroup_le [Nonempty L] [Nonempty O] {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    (hL : Cardinal.mk L ≤ k) (hO : Cardinal.mk O ≤ k) :
    let _ : NonUnitalRing (PathTableRing (L:=L) (O:=O) hr) :=
      contractedRing (axesFor L) hr (terminalContract (axesFor L) r (integralColorTable T))
    Cardinal.mk (OnePlus (PathTableRing (L:=L) (O:=O) hr)) ≤ k :=
  mk_actualPathGroup_le (axesFor L) hr (integralColorTable T) hk
    (fun _ => mk_integralColorBasis_le hk hL) (mk_integralColorBasis_le hk hO)

theorem pathTableGroup_exact_class (x : Segment 0 r → L) :
    let _ : NonUnitalRing (PathTableRing (L:=L) (O:=O) hr) :=
      contractedRing (axesFor L) hr (terminalContract (axesFor L) r (integralColorTable T))
    lower (OnePlus (PathTableRing (L:=L) (O:=O) hr)) r = ⊥ ∧
      lower (OnePlus (PathTableRing (L:=L) (O:=O) hr)) (r-1) ≠ ⊥ :=
  actualIntegralTensor_nonzero_exact_class (axesFor L) hr (integralColorTable T)
    (fun i => colorBasis (x i)) (by rw [integralColorTable_reads]; exact colorBasis_ne_zero (T x))


end InvariantsUniversality.LastLayer1581
end

set_option autoImplicit false

open scoped Cardinal TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups

universe u v w

variable {r : ℕ} (hr : 0 < r) {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
variable (T : Array r a (Slot a))

include ha in
theorem padded_path_size :
    let _ := paddedPathRingInstance hr T
    Cardinal.mk (OnePlus (PaddedPathRing (L:=Slot a) (O:=Slot a) hr)) ≤ a := by
  let _ : Nonempty (Slot a) := slot_nonempty ha
  exact mk_pathTableGroup_le hr (paddedTable hr T) ha (slot_sum_size ha) (Cardinal.mk_ord_toType a).le

def paddedPathDatum : IntegralPathDatum.{u} r where
  axis := axesFor (Slot a ⊕ Slot a)
  axisGroup := fun _ => inferInstance
  out := Slot a →₀ ℤ
  outGroup := inferInstance
  tensor := integralColorTable (paddedTable hr T)

def actualPathTableCode (exactClass : Bool) : PathClassCode hr exactClass a := by
  letI := paddedPathRingInstance hr T
  let C := OnePlus (PaddedPathRing (L:=Slot a) (O:=Slot a) hr)
  let hC := padded_path_size hr ha T
  refine ⟨normalGroup C hC,?_⟩
  let _ : Group (normalGroup C hC).verts := (normalGroup C hC).group
  refine ⟨paddedPathDatum hr T,⟨normalGroupIso hC⟩,?_⟩
  intro _
  exact (pathTableGroup_exact_class hr (paddedTable hr T) (fun _ => Sum.inr (zeroSlot ha))).2

/-- The normalized path guest uses the same contracted ring instance as its word presentation. -/
theorem actualPathTableCode_val (exactClass : Bool) :
    let _ := paddedPathRingInstance hr T
    (actualPathTableCode hr ha T exactClass).val =
      normalGroup (OnePlus (PaddedPathRing (L:=Slot a) (O:=Slot a) hr))
        (padded_path_size hr ha T) := rfl


end InvariantsUniversality.LastLayer1581
end

set_option autoImplicit false

open scoped Cardinal TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Ch17.JointGroups IU.Root.Packing

universe u

variable {r : ℕ} {a b : Cardinal.{u}}

/-- The literal physical signed path word reads the same padded table in arbitrary external hosts. -/
theorem actualPathExternalCover_gives_weak (hr : 0 < r) (ha : ℵ₀ ≤ a)
    (exactClass : Bool) (q : Cardinal.{u}) :
    actualPathExternalCover hr exactClass a b q → WeakArrayCover r a b q := by
  refine cofinalAt_of_coding (R := WeakArrayReceives (r:=r) (a:=a) (b:=b))
    (S := fun (G : PathClassCode hr exactClass a) (H : BoundedGroup b) => G.val.receives H)
    (fun T => actualPathTableCode hr ha T exactClass) (fun H => lastLayerHostArray H r) ?_ q
  intro T H h
  let _ : NonUnitalRing (PaddedPathRing (L:=Slot a) (O:=Slot a) hr) :=
    paddedPathRingInstance hr T
  let G : Type u := OnePlus (PaddedPathRing (L:=Slot a) (O:=Slot a) hr)
  let hG : Cardinal.mk G ≤ a := padded_path_size hr ha T
  have hnorm : (normalGroup G hG).receives H := by
    simpa only [actualPathTableCode_val] using h
  have words : ActualWordTable T G := pathWordPresentation hr T
  exact lastLayerNormalizedHostArray_recovers H T words hG hnorm

theorem actualPathExternal_of_internal (hr : 0 < r) (exactClass : Bool) (q : Cardinal.{u}) :
    actualPathInternalCover hr exactClass a b q → actualPathExternalCover hr exactClass a b q :=
  cofinalAt_of_coding (fun G : PathClassCode hr exactClass a => G)
    (fun H : PathClassCode hr exactClass b => H.val) (fun _ _ h => h) q


end InvariantsUniversality.LastLayer1581
end

#print axioms InvariantsUniversality.LastLayer1581.pathWordPresentation
#print axioms InvariantsUniversality.LastLayer1581.actualPathTableCode
#print axioms InvariantsUniversality.LastLayer1581.actualPathTableCode_val
#print axioms InvariantsUniversality.LastLayer1581.actualPathExternalCover_gives_weak
#print axioms InvariantsUniversality.LastLayer1581.actualPathExternal_of_internal
