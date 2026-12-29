import PFJ.Branch
import PFJ.EdgeKernel

/-! The two observation masks, and eventual agreement of their overlap
with the mask supplied by the actual common branches. -/

open Function Filter
open InvariantsUniversality.JPCube (Cantor)
open PFJ.Cyclic

noncomputable section
namespace PFJ.Tree

variable {m k : ℕ}

def seen (k : ℕ) (S : Finset (Fin m)) (z : Fin m → Cantor) : Pack.Mask k :=
  Geo.mask (sel S z)

def overlap (k : ℕ) (S T : Finset (Fin m)) (z : Fin m → Cantor) : Pack.Mask k :=
  fun e j => seen k S z e j && seen k T z e j

def exclusive (k : ℕ) (S T : Finset (Fin m)) (z : Fin m → Cantor) : Pack.Mask k :=
  fun e j => seen k S z e j && !seen k T z e j

theorem disjoint_masks (S T : Finset (Fin m)) (z : Fin m → Cantor) (e : ℕ) (j : Fin k) :
    (overlap k S T z e j = true →
      exclusive k S T z e j = false ∧ exclusive k T S z e j = false) ∧
    (exclusive k S T z e j = true → exclusive k T S z e j = false) := by
  unfold overlap exclusive
  cases seen k S z e j <;> cases seen k T z e j <;> decide

theorem left_mask (S T : Finset (Fin m)) (z : Fin m → Cantor) :
    Color.union (overlap k S T z) (exclusive k S T z) = seen k S z := by
  funext e j
  unfold Color.union overlap exclusive
  cases seen k S z e j <;> cases seen k T z e j <;> rfl

theorem right_mask (S T : Finset (Fin m)) (z : Fin m → Cantor) :
    Color.union (overlap k S T z) (exclusive k T S z) = seen k T z := by
  funext e j
  unfold Color.union overlap exclusive
  cases seen k S z e j <;> cases seen k T z e j <;> rfl

@[fun_prop] theorem seen_cont (S : Finset (Fin m)) : Continuous (seen k S) :=
  (Geo.continuous_mask k).comp (continuous_pi fun i => continuous_apply (i : Fin m))

private theorem seen_at (S : Finset (Fin m)) (e : ℕ) (j : Fin k) :
    Continuous (fun z => seen k S z e j) :=
  (continuous_apply j).comp ((continuous_apply e).comp (seen_cont S))

@[fun_prop] theorem overlap_cont (S T : Finset (Fin m)) : Continuous (overlap k S T) :=
  continuous_pi fun e => continuous_pi fun j =>
    (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && p.2)).comp
      ((seen_at S e j).prodMk (seen_at T e j))

@[fun_prop] theorem exclusive_cont (S T : Finset (Fin m)) : Continuous (exclusive k S T) :=
  continuous_pi fun e => continuous_pi fun j =>
    (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && !p.2)).comp
      ((seen_at S e j).prodMk (seen_at T e j))

theorem eventual_overlap (S T : Finset (Fin m)) {z : Fin m → Cantor} (hz : Injective z) :
    overlap k S T z =ᶠ[atTop] seen k (S ∩ T) z := by
  have hall : ∀ᶠ e in atTop, ∀ a b : Fin m, ∀ i : Fin k,
      Geo.sees (z a) e i = true → Geo.sees (z b) e i = true → a = b := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases h : a = b
    · exact Eventually.of_forall fun _ _ _ _ => h
    filter_upwards [Geo.sees_eventually (k := k) (hz.ne h)] with e he i ha hb
    exact False.elim (Bool.false_ne_true ((he i ha).symm.trans hb))
  filter_upwards [hall] with e he
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [overlap, seen, Bool.and_eq_true, Geo.mask_iff]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have hab := he a b i ha hb
    exact ⟨⟨a, Finset.mem_inter.mpr ⟨a.2, hab.symm ▸ b.2⟩⟩, ha⟩
  · rintro ⟨a,ha⟩
    obtain ⟨haS,haT⟩ := Finset.mem_inter.mp a.2
    exact ⟨⟨⟨a,haS⟩,ha⟩,⟨⟨a,haT⟩,ha⟩⟩

end PFJ.Tree

