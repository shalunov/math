module
public import IU156Conjugation
public import JointGroupsCommutatorFormExact

/-! Theorem 15.6.1, p. 297. Collection in class two. Insert a variable,
move all its powers to the front and put the resulting pair commutators
at the end. The latter are central, so their order does not matter. -/
@[expose] public section
open scoped commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.GroupWord
noncomputable section

def vars : GroupWord → Finset ℕ
  | .one => ∅
  | .var i => {i}
  | .inv p => p.vars
  | .mul p q => p.vars ∪ q.vars

def power : GroupWord → ℕ → ℤ
  | .one, _ => 0
  | .var i, j => if j = i then 1 else 0
  | .inv p, i => -p.power i
  | .mul p q, i => p.power i + q.power i

/-- Put variable i first. The correction uses [xⱼ,xᵢ] for j ≠ i. -/
def pairs : GroupWord → ℕ → ℕ → ℤ
  | .one, _, _ | .var _, _, _ => 0
  | .inv p, i, j => -p.pairs i j + p.power j * p.power i
  | .mul p q, i, j => p.pairs i j + q.pairs i j + p.power j * q.power i

variable {G : Type u} [Group G]

def cut (p : GroupWord) (v : ℕ → G) (s : Finset ℕ) : G :=
  p.eval (fun i => if i ∈ s then v i else 1)

theorem cut_vars (p : GroupWord) (v : ℕ → G) (s : Finset ℕ) (hs : p.vars ⊆ s) :
    p.cut v s = p.eval v := by
  unfold cut
  induction p with
  | one => rfl
  | var i => exact ite_eq_left (hs (Finset.mem_singleton_self i))
  | inv p ih => rw [eval, eval, ih hs]
  | mul p q ih jh =>
    rw [vars, Finset.union_subset_iff] at hs
    rw [eval, eval, ih hs.1, jh hs.2]

theorem cut_empty (p : GroupWord) (v : ℕ → G) : p.cut v ∅ = 1 := by
  unfold cut
  induction p <;> simp_all [eval]

variable (hc : ClassTwo G)

def comm (x : G) : G →* Subgroup.center G where
  toFun y := ⟨⁅y,x⁆, Subgroup.mem_center_iff.mpr (fun z => (hc z y x).eq)⟩
  map_one' := Subtype.ext (commutatorElement_one_left x)
  map_mul' y z := Subtype.ext (hc.mul_commutator_left y z x)

theorem shift (y x : G) (b : ℤ) :
    y * x ^ b = x ^ b * y * ((comm hc x y ^ b : Subgroup.center G) : G) := by
  let f : G →* G :=
    { toFun := fun z => ⁅y, z⁆
      map_one' := commutatorElement_one_right y
      map_mul' := fun z t => hc.mul_commutator_right y z t }
  have h : ((comm hc x y ^ b : Subgroup.center G) : G) = ⁅y, x ^ b⁆ := (map_zpow f x b).symm
  rw [h, (hc (x ^ b * y) y (x ^ b)).eq, commutatorElement_def]
  simp [mul_assoc]

theorem collect_mul (x y z : G) (a b : ℤ) (r t : Subgroup.center G) :
    (x ^ a * y * r) * (x ^ b * z * t) =
      x ^ (a + b) * (y * z) * ((r * t * comm hc x y ^ b : Subgroup.center G) : G) := by
  have cent (p : Subgroup.center G) (w : G) : (p : G) * w = w * p :=
    (Subgroup.mem_center_iff.mp p.property w).symm
  rw [mul_assoc (x^a * y), cent, ← mul_assoc, ← mul_assoc (x^a * y), ← mul_assoc (x^a * y),
    mul_assoc (x^a) y (x^b), shift hc, ← mul_assoc (x^a), ← mul_assoc (x^a), ← zpow_add]
  simp only [Subgroup.coe_mul, mul_assoc]
  rw [cent (comm hc x y ^ b), cent t r]
  simp only [mul_assoc]

theorem collect_inv (x y : G) (a : ℤ) (r : Subgroup.center G) :
    (x ^ a * y * r)⁻¹ =
      x ^ (-a) * y⁻¹ * ((r⁻¹ * comm hc x y ^ a : Subgroup.center G) : G) := by
  rw [inv_eq_iff_mul_eq_one, collect_mul hc]
  simp [← mul_assoc]

local instance : CommGroup (Subgroup.center G) where
  __ := (inferInstance : Group (Subgroup.center G))
  mul_comm x y := Subtype.ext (Subgroup.mem_center_iff.mp y.property x)

theorem comm_cut (p : GroupWord) (v : ℕ → G) (s : Finset ℕ) (x : G) :
    comm hc x (p.cut v s) = ∏ j ∈ s, comm hc x (v j) ^ p.power j := by
  unfold cut
  induction p with
  | one => simp [power, eval]
  | var i => simp [power, eval, apply_ite (comm hc x), pow_ite]
  | inv p ih => simp only [eval, power, map_inv, ih, zpow_neg, Finset.prod_inv_distrib]
  | mul p q ih jh =>
    simp only [eval, power, map_mul, ih, jh, zpow_add, Finset.prod_mul_distrib]

def tail (p : GroupWord) (v : ℕ → G) (i : ℕ) (s : Finset ℕ) : Subgroup.center G :=
  ∏ j ∈ s, comm hc (v i) (v j) ^ p.pairs i j

theorem collect (p : GroupWord) (v : ℕ → G) (i : ℕ) (s : Finset ℕ) (hi : i ∉ s) :
    p.cut v (insert i s) = (v i ^ p.power i * p.cut v s) * tail hc p v i s := by
  induction p with
  | one => simp [cut, eval, power, tail, pairs]
  | var j =>
    by_cases he : i = j
    · subst j
      simp [cut, eval, power, tail, pairs, hi]
    · simp [cut, eval, power, tail, pairs, he, Ne.symm he]
  | mul p q ih jh =>
    have ht : tail hc (.mul p q) v i s =
        tail hc p v i s * tail hc q v i s * comm hc (v i) (p.cut v s) ^ q.power i := by
      simp only [tail, pairs, zpow_add, zpow_mul, Finset.prod_mul_distrib, Finset.prod_zpow,
        comm_cut]
    change p.cut v (insert i s) * q.cut v (insert i s) =
      v i ^ (p.power i + q.power i) * (p.cut v s * q.cut v s) * tail hc (.mul p q) v i s
    rw [ih, jh, ht, collect_mul hc]
  | inv p ih =>
    have ht : tail hc (.inv p) v i s =
        (tail hc p v i s)⁻¹ * comm hc (v i) (p.cut v s) ^ p.power i := by
      simp only [tail, pairs, zpow_add, zpow_neg, zpow_mul, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib, Finset.prod_zpow, comm_cut]
    change (p.cut v (insert i s))⁻¹ =
      v i ^ (-p.power i) * (p.cut v s)⁻¹ * tail hc (.inv p) v i s
    rw [ih, ht, collect_inv hc]

include hc

/-- Setting all but one variable, and then all but two, to the identity
isolates the coefficients. Conversely the same collection step reconstructs
the word on any finite set of variables. -/
theorem tests (p : GroupWord) :
    (∀ v : ℕ → G, p.eval v = 1) ↔
      (∀ i, ∀ x : G, x ^ p.power i = 1) ∧
      (∀ i j, i ≠ j → ∀ x y : G, ⁅x, y⁆ ^ p.pairs i j = 1) := by
  constructor
  · intro hp
    have hz (v : ℕ → G) (s : Finset ℕ) : p.cut v s = 1 := hp _
    have first (i : ℕ) (x : G) : x ^ p.power i = 1 := by
      have he := hz (fun _ => x) (insert i ∅)
      rw [collect hc p _ i ∅ (by simp), cut_empty] at he
      simpa [tail] using he
    refine ⟨first, ?_⟩
    intro i j hij x y
    let v : ℕ → G := fun l => if l = i then y else x
    have he := hz v (insert i {j})
    rw [collect hc p v i {j} (by simpa using hij), hz, first, one_mul, one_mul] at he
    rw [tail, Finset.prod_singleton, Subgroup.coe_zpow] at he
    change ⁅v j, v i⁆ ^ p.pairs i j = 1 at he
    simpa [v, hij.symm] using he
  · rintro ⟨hp, hq⟩ v
    have hz (s : Finset ℕ) : p.cut v s = 1 := by
      induction s using Finset.induction_on with
      | empty => exact cut_empty p v
      | @insert i s hi ih =>
        have ht : tail hc p v i s = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          apply Subtype.ext
          exact hq i j (fun e => hi (e.symm ▸ hj)) (v j) (v i)
        rw [collect hc p v i s hi, hp, ih, ht, Subgroup.coe_one, one_mul, one_mul]
    exact (cut_vars p v p.vars (Finset.Subset.refl _)).symm.trans (hz _)

#print axioms collect
#print axioms tests
end
end IU.Root.Ch17.JointGroups.Boundary.GroupWord
