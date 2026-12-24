import IUMarkedExhaustionPi03Stock
import IUMarkedFreezeTheorem948Stock

namespace InvariantsUniversality.MarkedFreeze.ExhaustionRoster
open Set Filter Function Topology TopologicalSpace MeasureTheory
open MarkedRoster (Base Row R sameBase)
open JPCube (Cantor)
open scoped Classical
noncomputable section

def FiniteRows (D : Set (ℕ×ℕ)) : Prop :=
  ∃ n : ℕ,∀ p∈D,p.1<n

def RKRowMap (I : BorelNatIdeal) (r : ℕ→ℕ×ℕ) : Prop :=
  ∀ D : Set (ℕ×ℕ), FiniteRows D ↔ I.small (r ⁻¹' D)

abbrev MarkedGrid := ℕ→Base
def gridHeadDisagree (x y : MarkedGrid) : Set (ℕ×ℕ) :=
  {p | (x p.1 p.2).val 0≠(y p.1 p.2).val 0}
def markedFiniteRows (x y : MarkedGrid) : Prop :=
  (∀ p : ℕ×ℕ,R (x p.1 p.2) (y p.1 p.2)) ∧ FiniteRows (gridHeadDisagree x y)

def bitRoster (b : Bool) : Row :=
  if b then MarkedRoster.rowPermHomeo (Equiv.swap 0 1) (defaultBase 0) else defaultBase 0

theorem bitRoster_continuous : Continuous bitRoster := continuous_of_discreteTopology

theorem bitRoster_R (b c : Bool) : R (bitRoster b) (bitRoster c) := by
  have h (b : Bool) : R (defaultBase 0) (bitRoster b) := by
    cases b
    · exact R.iseqv.refl _
    · apply (MarkedRoster.row_comparison_exact _ _).mpr
      refine ⟨Equiv.swap 0 1,((finite_singleton 0).union (finite_singleton 1)).subset ?_,?_⟩
      · intro i hi
        by_contra! hn
        exact hi (Equiv.swap_apply_of_ne_of_ne (fun e=>hn (.inl e)) (fun e=>hn (.inr e)))
      · intro i
        rfl
  exact R.iseqv.trans (R.iseqv.symm (h b)) (h c)

theorem bitRoster_head_eq (b c : Bool) :
    (bitRoster b).val 0=(bitRoster c).val 0 ↔ b=c := by
  cases b <;> cases c <;> simp only [Bool.false_eq_true, Bool.true_eq_false, iff_false]
  · intro h
    apply Nat.zero_ne_one
    apply (defaultBase 0).property
    simpa [bitRoster,MarkedRoster.rowPermHomeo] using h
  · intro h
    apply Nat.one_ne_zero
    apply (defaultBase 0).property
    simpa [bitRoster,MarkedRoster.rowPermHomeo] using h

theorem bitGrid_reduces : BorelRed EOne markedFiniteRows := by
  let g (x : Matrix) : MarkedGrid := fun i j=>bitRoster (x i j)
  have hg : Measurable g := measurable_pi_iff.mpr fun i=>measurable_pi_iff.mpr fun j=>
    (measurable_of_countable bitRoster).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  refine ⟨g,hg,fun x y=>?_⟩
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨fun p=>bitRoster_R _ _,⟨n,fun p hp=>?_⟩⟩
    by_contra! h
    exact hp ((bitRoster_head_eq _ _).mpr (congrFun (hn p.1 h) p.2))
  · rintro ⟨_,⟨n,hn⟩⟩
    refine ⟨n,fun i hi=>funext fun j=>?_⟩
    by_contra h
    exact (not_lt_of_ge hi) (hn (i,j) (fun e=>h ((bitRoster_head_eq _ _).mp e)))

theorem exists_retained_rows (I : BorelNatIdeal) {r : ℕ→ℕ×ℕ} (hr : RKRowMap I r) :
    ∃ n : ℕ,∀ p : ℕ×ℕ,n≤p.1 → ∃ i,r i=p := by
  have h : r ⁻¹' (range r)ᶜ = ∅ := by ext i; simp
  obtain ⟨n,hn⟩ := (hr (range r)ᶜ).mpr (h.symm ▸ I.finite ∅ finite_empty)
  refine ⟨n,fun p hp=>?_⟩
  by_contra h
  exact (not_lt_of_ge hp) (hn p h)

def rkLift (r : ℕ→ℕ×ℕ) (n : ℕ) (x : MarkedGrid) : Base :=
  fun i=>if n≤(r i).1 then x ((r i).1-n) (r i).2 else defaultBase 0

theorem rkLift_measurable (r : ℕ→ℕ×ℕ) (n : ℕ) : Measurable (rkLift r n) := by
  apply measurable_pi_iff.mpr
  intro i
  exact by
    by_cases hi : n≤(r i).1
    · have h : (fun x : MarkedGrid=>rkLift r n x i) =
          fun x=>x ((r i).1-n) (r i).2 := funext fun _=>ite_eq_left hi
      rw [h]
      exact (measurable_pi_apply (X:=fun _ : ℕ=>Row) (r i).2).comp
        (measurable_pi_apply (X:=fun _ : ℕ=>Base) ((r i).1-n))
    · simpa only [rkLift,ite_eq_right hi] using (measurable_const : Measurable (fun _ : MarkedGrid=>defaultBase 0))

def shiftedHeadDisagree (n : ℕ) (x y : MarkedGrid) : Set (ℕ×ℕ) :=
  {p | n≤p.1 ∧ ((p.1-n),p.2)∈gridHeadDisagree x y}

theorem rkLift_head (r : ℕ→ℕ×ℕ) (n : ℕ) (x y : MarkedGrid) :
    headDifferences (rkLift r n x) (rkLift r n y) = r ⁻¹' shiftedHeadDisagree n x y := by
  ext i
  by_cases h : n≤(r i).1 <;> simp [headDifferences, rkLift, shiftedHeadDisagree,gridHeadDisagree,h]

theorem shiftedHeadDisagree_small (n : ℕ) (x y : MarkedGrid) :
    FiniteRows (shiftedHeadDisagree n x y) ↔ FiniteRows (gridHeadDisagree x y) := by
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m,fun p hp=>lt_of_le_of_lt (Nat.le_add_left _ _) (hm (n+p.1,p.2)
      ⟨Nat.le_add_right _ _,by simpa using hp⟩)⟩
  · rintro ⟨m,hm⟩
    refine ⟨n+m,fun p hp=>?_⟩
    have h := hm (p.1-n,p.2) hp.2
    have h' := hp.1
    omega

theorem rkLift_base (r : ℕ→ℕ×ℕ) (n : ℕ) (h : ∀ p : ℕ×ℕ,n≤p.1 → ∃ i,r i=p)
    (x y : MarkedGrid) : sameBase (rkLift r n x) (rkLift r n y) ↔
      ∀ p : ℕ×ℕ,R (x p.1 p.2) (y p.1 p.2) := by
  constructor
  · intro he p
    obtain ⟨i,hi⟩ := h (n+p.1,p.2) (Nat.le_add_right _ _)
    have d := he i
    simpa [rkLift,hi] using d
  · intro he i
    by_cases hi : n≤(r i).1
    · simpa only [rkLift,ite_eq_left hi] using he ((r i).1-n,(r i).2)
    · simpa only [rkLift,ite_eq_right hi] using R.iseqv.refl (defaultBase 0)

theorem markedFiniteRows_RK (I : BorelNatIdeal) {r : ℕ→ℕ×ℕ} (hr : RKRowMap I r) :
    BorelRed markedFiniteRows (IdealHead I) := by
  obtain ⟨n,hn⟩ := exists_retained_rows I hr
  refine ⟨rkLift r n,rkLift_measurable r n,fun x y=>?_⟩
  unfold markedFiniteRows IdealHead
  rw [rkLift_base r n hn, rkLift_head, ←hr, shiftedHeadDisagree_small]

theorem eOne_RK_idealHead (I : BorelNatIdeal) {r : ℕ→ℕ×ℕ} (hr : RKRowMap I r) :
    BorelRed EOne (IdealHead I) := bitGrid_reduces.trans (markedFiniteRows_RK I hr)

end
end InvariantsUniversality.MarkedFreeze.ExhaustionRoster

#print axioms InvariantsUniversality.MarkedFreeze.ExhaustionRoster.markedFiniteRows_RK
#print axioms InvariantsUniversality.MarkedFreeze.ExhaustionRoster.eOne_RK_idealHead
