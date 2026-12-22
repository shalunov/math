module
public import Frontier13
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo

/-- Rectangular coherence on every segment whose moving coordinates may
    still be differentiated. In particular, while one coordinate is saturated,
    differentiating in any other unsaturated direction is still required. -/
def StrongCoherent {p : ℕ} (r : ℕ) (D : Data p) :=
  ∀ a, (∀ i, a i ≤ r) → ∀ x y, cube x → cube y →
    (∀ i, x i ≠ y i → a i < r) → ∀ t ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun s => D a (mix x y s))
      (∑ i, (y i - x i) * D (bump a i) (mix x y t)) t

theorem StrongCoherent.weak {p r : ℕ} {D : Data p} (h : StrongCoherent r D) : Coherent r D :=
  fun a ha x y hx hy => h a (fun i => (ha i).le) x y hx hy (fun i _ => ha i)

theorem strong_of_higher {p r s : ℕ} {D : Data p} (h : Coherent s D) (hrs : r < s) :
    StrongCoherent r D :=
  fun a ha x y hx hy _ => h a (fun i => (ha i).trans_lt hrs) x y hx hy

def StrongJetBound {p : ℕ} (r B : ℕ) (f : Space p → ℝ) :=
  (∀ x, cube x → |f x| ≤ 1) ∧ ∃ D : Data p, StrongCoherent r D ∧ D 0 = f ∧
    ∀ a, (∀ i, a i ≤ r) → ∀ x, cube x → |D a x| ≤ B

theorem StrongJetBound.weak {p r B : ℕ} {f : Space p → ℝ} (h : StrongJetBound r B f) :
    JetBound r B f := by
  obtain ⟨ho,D,hd,he,hb⟩ := h
  exact ⟨ho,D,hd.weak,he,hb⟩

theorem strong_jet_of_higher {p r s B : ℕ} {f : Space p → ℝ} (h : JetBound s B f) (hrs : r < s) :
    StrongJetBound r B f := by
  obtain ⟨ho,D,hd,he,hb⟩ := h
  exact ⟨ho,D,strong_of_higher hd hrs,he,fun a ha => hb a (fun j => (ha j).trans hrs.le)⟩

def StrongUnitCharts (n p r : ℕ) :=
  ∀ A : Set (Set (Space n)), Family true A → (∀ X ∈ A, DimLE p X) →
    (∀ X ∈ A, ∀ x ∈ X, inBox x) →
    ∃ K B : ℕ, ∀ X ∈ A, ∃ g : Fin K → Space p → Space n,
      (∀ i j, StrongJetBound r B (fun u => g i u j)) ∧
      ∀ x ∈ X, ∃ i u, cube u ∧ g i u = x

theorem StrongUnitCharts.weak {n p r : ℕ} (h : StrongUnitCharts n p r) : UnitCharts n p r := by
  intro A hA hd hb
  obtain ⟨K,B,hK⟩ := h A hA hd hb
  refine ⟨K,B,?_⟩
  intro X hx
  obtain ⟨g,hg,hcov⟩ := hK X hx
  exact ⟨g,fun i j => (hg i j).weak,hcov⟩

theorem strong_unit_of_higher {n p r s : ℕ} (h : UnitCharts n p s) (hrs : r < s) :
    StrongUnitCharts n p r := by
  intro A hA hd hb
  obtain ⟨K,B,hK⟩ := h A hA hd hb
  refine ⟨K,B,?_⟩
  intro X hx
  obtain ⟨g,hg,hcov⟩ := hK X hx
  exact ⟨g,fun i j => strong_jet_of_higher (hg i j) hrs,hcov⟩

/-- The literal parent orders are cofinal. No replacement of the original
    target or revision of a published declaration is necessary. -/
theorem parent_orders_cofinal (n p r : ℕ) :
    r < order p (heightExponent n (12*(r+1))) := by
  let w := heightExponent n (12*(r+1))
  have hw : r+1 ≤ w := by
    unfold w heightExponent budget
    have h := Nat.le_mul_of_pos_left (12*(r+1)) (Nat.succ_pos (cost n))
    exact (show r+1 ≤ 12*(r+1) by omega).trans h
  have hS : 0 < (p+1)*side p w := Nat.mul_pos (Nat.succ_pos p) (by unfold side; omega)
  have he := Nat.le_mul_of_pos_right w hS
  change r < (1+w*((p+1)*side p w))*2
  omega

theorem all_orders_strong_iff (n p : ℕ) :
    (∀ r, UnitCharts n p r) ↔ ∀ r, StrongUnitCharts n p r :=
  ⟨fun h r => strong_unit_of_higher (h (r+1)) (by omega),fun h r => (h r).weak⟩

end EAC.ResultI.Count.HP.Geo
namespace EAC.ResultI.Count.HP.Path
open Geo

theorem higher_iff_strong :
    HigherInput ↔ ∀ k p r, 2 ≤ k → 2 ≤ p → p < k → StrongUnitCharts k p r := by
  constructor
  · intro H k p r hk hp hpk
    exact strong_unit_of_higher (H k (r+1) hk (by omega) p hp hpk) (parent_orders_cofinal k p r)
  intro H k m hk hm p hp hpk
  exact (H k p _ hk hp hpk).weak

theorem chart_input_iff_strong :
    ChartInput ↔ ∀ k p r, 2 ≤ k → 0 < p → p < k → StrongUnitCharts k p r := by
  constructor
  · intro H k p r hk hp hpk
    exact strong_unit_of_higher (H k (r+1) hk (by omega) p hp hpk) (parent_orders_cofinal k p r)
  intro H k m hk hm p hp hpk
  exact (H k p _ hk hp hpk).weak

end EAC.ResultI.Count.HP.Path
end
