import IU931FanMeagre

/-! A common generic tail for Borel tests on all pairs of finite prefixes.
The alphabets can grow independently and are retained at the selected levels. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Filter PiNat

abbrev WordAt (a : ℕ → ℕ) (p : ℕ) := ∀ i : Fin p, Fin (a i.val+2)
variable {a : ℕ → ℕ} {p : ℕ}

def writeFan (b : WordAt a p) (x : Fan a) : Fan a :=
  fun j => if h : j < p then b ⟨j,h⟩ else x j

def readFan (p : ℕ) (x : Fan a) : WordAt a p := fun i => x i.val

theorem writeFan_open (b : WordAt a p) :
    Continuous (writeFan b) ∧ IsOpenMap (writeFan b) := by
  let d (j : ℕ) (z : Fin (a j+2)) := if h : j < p then b ⟨j,h⟩ else z
  change Continuous (Pi.map d) ∧ IsOpenMap (Pi.map d)
  refine ⟨Continuous.piMap fun j => continuous_of_discreteTopology,
    IsOpenMap.piMap (fun _ _ _ => isOpen_discrete _) ?_⟩
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop p] with j hj
  exact fun y => ⟨y, dite_eq_right hj.not_gt⟩

theorem fan_cyl {U : Set (Fan a)} (op : IsOpen U) {x : Fan a} (hx : x ∈ U) :
    ∃ l : ℕ, ∀ y : Fan a, (∀ j < l, y j = x j) → y ∈ U := by
  obtain ⟨_,⟨b,l,rfl⟩,h,sub⟩ :=
    (isTopologicalBasis_cylinders (fun j => Fin (a j+2))).exists_subset_of_mem_open hx op
  exact ⟨l,fun y hy => sub (mem_cylinder_iff.mpr fun j hj =>
    (hy j hj).trans (mem_cylinder_iff.mp h j hj))⟩

private theorem rich_hits {s : ℕ → Fan a}
    (rich : ∀ l (x : Fan a), ∃ n ≥ l, ∀ j < l, s n j = x j) (l : ℕ) :
    ∀ᶠ x in residual (Fan a), ∃ n ≥ l, ∀ j < n, s n j = x j := by
  let H := ⋃ n ≥ l, cylinder (s n) n
  have op : IsOpen H := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_cylinder _ _ _
  have hd : Dense H := by
    apply dense_iff_inter_open.mpr
    rintro U hU ⟨x,hx⟩
    obtain ⟨b,sub⟩ := fan_cyl hU hx
    obtain ⟨n,hn,h⟩ := rich (max l b) x
    exact ⟨s n,sub _ (fun j hj => h j (hj.trans_le (le_max_right _ _))),
      mem_iUnion₂.mpr ⟨n,(le_max_left _ _).trans hn,self_mem_cylinder _ _⟩⟩
  filter_upwards [residual_of_dense_open op hd] with x hx
  obtain ⟨n,hn,h⟩ := mem_iUnion₂.mp hx
  exact ⟨n,hn,fun j hj => (mem_cylinder_iff.mp h j hj).symm⟩

theorem fan_tests {I : Type} [Countable I] (C : I → Set (Fan a))
    (bp : ∀ i, BaireMeasurableSet (C i)) {s : ℕ → Fan a}
    (rich : ∀ l (x : Fan a), ∃ n ≥ l, ∀ j < l, s n j = x j) :
    ∃ (α : Fan a) (U : ℕ → Set (Fan a)), (∀ n, IsOpen (U n)) ∧
      (∀ p (b : WordAt a p) n, writeFan b α ∈ U n) ∧
      (∀ i, α ∈ C i → ∃ N : ℕ, ∀ x ∈ ⋂ n, U n, (∀ j < N, x j = α j) → x ∈ C i) ∧
      (∀ l, ∃ n ≥ l, ∀ j < n, s n j = α j) := by
  choose O op eq using fun i => (bp i).residualEq_isOpen
  have agree : {x : Fan a | ∀ i, x ∈ C i ↔ x ∈ O i} ∈ residual (Fan a) :=
    eventually_countable_forall.mpr fun i => eventuallyEqSet_iff.mp (eq i)
  obtain ⟨D,sub,gd,hd⟩ := mem_residual.mp agree
  have res : D ∈ residual (Fan a) := mem_residual.mpr ⟨D,subset_rfl,gd,hd⟩
  have edits : ∀ᶠ x in residual (Fan a), ∀ p (b : WordAt a p), writeFan b x ∈ D :=
    eventually_countable_forall.mpr fun p => eventually_countable_forall.mpr fun b =>
      tendsto_residual_of_isOpenMap (writeFan_open b).1 (writeFan_open b).2 res
  have hits := eventually_countable_forall.mpr (rich_hits rich)
  obtain ⟨α,⟨hα,ed⟩,matchα⟩ := (dense_of_mem_residual
    ((Filter.Eventually.and (show ∀ᶠ x in residual (Fan a), x ∈ D from res) edits).and hits)).nonempty
  obtain ⟨U,hU,hD⟩ := gd.eq_iInter_nat
  refine ⟨α,U,hU,fun p b n => mem_iInter.mp (hD ▸ ed p b) n,?_,matchα⟩
  intro i hi
  obtain ⟨N,inside⟩ := fan_cyl (op i) ((sub hα i).mp hi)
  exact ⟨N,fun x hx h => (sub (show x ∈ D from hD.symm ▸ hx) i).mpr (inside x h)⟩

end InvariantsUniversality.ProductsAndOrbit931
