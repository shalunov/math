import IUMarkedExhaustionRKDegreeStock

namespace InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity
open Set Filter Function Topology TopologicalSpace MeasureTheory
open Submeasure
open scoped Classical Topology
noncomputable section

abbrev TailBits (S : Set ℕ) := S→Bool
abbrev TailGroup (M : ExhaustionMass) := Exhausted M (Equiv.Perm Bool)

local instance : TopologicalSpace (Equiv.Perm Bool) := ⊥
local instance : DiscreteTopology (Equiv.Perm Bool) := ⟨rfl⟩

instance tailBitsAction (M : ExhaustionMass) (S : Set ℕ) : MulAction (TailGroup M) (TailBits S) where
  smul g x := fun i=>g.val i (x i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance tailBitsContinuousAction (M : ExhaustionMass) (S : Set ℕ) :
    ContinuousSMul (TailGroup M) (TailBits S) := by
  constructor
  apply continuous_pi
  intro i
  have h : Continuous (fun p : Equiv.Perm Bool×Bool=>p.1 p.2) := continuous_of_discreteTopology
  exact h.comp (((Exhausted.coordinate_continuous (A:=Equiv.Perm Bool) M i.val).comp continuous_fst).prodMk
    ((continuous_apply i).comp continuous_snd))

def flipPerm : Equiv.Perm Bool := Equiv.swap false true

theorem flipPerm_apply (b : Bool) : flipPerm b = !b := by
  cases b <;> simp [flipPerm]

theorem flipPerm_ne_one : flipPerm≠1 := fun h=>by
  have e := congrArg (fun p : Equiv.Perm Bool=>p false) h
  simp [flipPerm_apply] at e

def singletonFlip (M : ExhaustionMass) (n : ℕ) : TailGroup M :=
  ⟨fun i=>if i=n then flipPerm else 1,M.exh_finite
    ((Set.finite_singleton n).subset (fun i hi=>by
      by_contra hn
      exact hi (ite_eq_right hn)))⟩

theorem singletonFlip_apply (M : ExhaustionMass) (S : Set ℕ) (n : ℕ)
    (x : TailBits S) (i : S) : (singletonFlip M n • x) i =
      if i.val=n then !x i else x i := by
  change (if i.val=n then flipPerm else 1) (x i) = _
  split_ifs <;> simp [flipPerm_apply]

theorem singletonFlip_dist_one (M : ExhaustionMass) (n : ℕ) :
    dist (singletonFlip M n) 1 = M.mass {n} := by
  rw [Exhausted.dist_def]
  have e : Diff (singletonFlip M n).val (1 : TailGroup M).val={n} := by
    ext i
    change (if i=n then flipPerm else 1)≠1 ↔ i=n
    by_cases h : i=n <;> simp [h,flipPerm_ne_one]
  rw [Exhausted.delta,e]

def tailDiff (S : Set ℕ) (x y : TailBits S) : Set ℕ :=
  {n | ∃ h : n∈S,x ⟨n,h⟩ ≠ y ⟨n,h⟩}

theorem tailDiff_orbit (M : ExhaustionMass) (S : Set ℕ) (x y : TailBits S) :
    M.Exh (tailDiff S x y) ↔ ∃ g : TailGroup M,g • x=y := by
  constructor
  · intro h
    let g (n : ℕ) : Equiv.Perm Bool := if n∈tailDiff S x y then flipPerm else 1
    have hs : Supp g⊆tailDiff S x y :=
      fun _ hn=>by by_contra h'; exact hn (ite_eq_right h')
    refine ⟨⟨g,M.exh_mono hs h⟩,funext fun i=>?_⟩
    change g i.val (x i) = y i
    by_cases he : x i=y i
    · have hi : i.val∉tailDiff S x y := fun ⟨_,hne⟩=>hne he
      simp only [g,ite_eq_right hi]
      exact he
    · have hi : i.val∈tailDiff S x y := ⟨i.property,he⟩
      rw [show g i.val=flipPerm from ite_eq_left hi,flipPerm_apply]
      revert he
      cases x i <;> cases y i <;> simp
  · rintro ⟨g,rfl⟩
    apply M.exh_mono ?_ g.property
    rintro n ⟨hn,he⟩ hh
    apply he
    change x ⟨n,hn⟩=g.val n (x ⟨n,hn⟩)
    change g.val n=1 at hh
    rw [hh]
    rfl

def tailRoster (S : Set ℕ) (x : TailBits S) : MarkedRoster.Base :=
  fun n=>ExhaustionRoster.bitRoster (if h : n∈S then x ⟨n,h⟩ else false)

theorem tailRoster_measurable (S : Set ℕ) : Measurable (tailRoster S) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases h : i∈S
  · rw [show (fun x : TailBits S=>tailRoster S x i)=
        ExhaustionRoster.bitRoster ∘ (fun x : TailBits S=>x ⟨i,h⟩) by
      funext x
      exact congrArg ExhaustionRoster.bitRoster (dite_eq_left h)]
    exact (measurable_of_countable ExhaustionRoster.bitRoster).comp
      (measurable_pi_apply (X:=fun _ : S=>Bool) ⟨i,h⟩)
  · simpa only [tailRoster,dite_eq_right h] using
      (measurable_const : Measurable (fun _ : TailBits S=>ExhaustionRoster.bitRoster false))

theorem tailRoster_exact (I : BorelNatIdeal) (S : Set ℕ) (x y : TailBits S) :
    IdealHead I (tailRoster S x) (tailRoster S y) ↔ I.small (tailDiff S x y) := by
  have hE : headDifferences (tailRoster S x) (tailRoster S y)=tailDiff S x y := by
    ext n
    by_cases h : n∈S
    · change ((tailRoster S x n).val 0≠(tailRoster S y n).val 0) ↔ _
      simp only [tailRoster,dite_eq_left h]
      exact (not_congr (ExhaustionRoster.bitRoster_head_eq (x ⟨n,h⟩) (y ⟨n,h⟩))).trans
        ⟨fun e=>⟨h,e⟩,fun ⟨_,e⟩=>e⟩
    · simp [headDifferences,tailRoster,h,tailDiff]
  exact ⟨fun h=>hE ▸ h.2,fun h=>⟨fun _=>ExhaustionRoster.bitRoster_R _ _,hE.symm ▸ h⟩⟩

end
end InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity

#print axioms InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity.tailDiff_orbit
#print axioms InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity.singletonFlip_dist_one
#print axioms InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity.tailRoster_exact
