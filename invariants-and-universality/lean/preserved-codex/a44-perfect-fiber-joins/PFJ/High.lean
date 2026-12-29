import PFJ.Order
import PFJ.RelativeCode

noncomputable section
open MeasureTheory Set Filter Function
open scoped Classical Topology
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41

namespace PFJ

def high : Filter Degree where
  sets := {S | OnCone (· ∈ S)}
  univ_sets := ⟨actualDegree (fun _ => false),fun _ _ => Set.mem_univ _⟩
  sets_of_superset := fun h sub => onCone_mono h (fun _ hx => sub hx)
  inter_sets := fun h g => cone_inter h g

instance : CountableInterFilter high where
  countable_sInter_mem := by
    intro S hS h
    have hm := countable_inter (p := fun s a => a ∈ s) hS h
    exact onCone_mono hm (fun _ hx => Set.mem_sInter.mpr hx)

theorem high_iff {p : Degree → Prop} : (∀ᶠ a in high, p a) ↔ OnCone p := Iff.rfl

theorem high_code (g : Cantor → Cantor) (U : Set Cantor) (hg : ContinuousOn g U) :
    ∀ᶠ a in high, ∀ d, a ≼ d → ∀ x ∈ U, actualDegree x ≼ d → actualDegree (g x) ≼ d := by
  let h : Cantor → Cantor := fun y => g (odd y)
  have hc : ContinuousOn h (odd ⁻¹' U) := hg.comp cont_odd.continuousOn (fun _ hx => hx)
  obtain ⟨c,hr⟩ := relative_code _ _ hc
  refine ⟨c,?_⟩
  intro a ha d hd x hx hxd
  have hpx : actualDegree (pair (rep d) x) = d := by
    rw [← dj_real,deg_rep]
    exact (dj_below.mpr ⟨Below.refl d,hxd⟩).antisymm (le_dj_left _ _)
  have hm : pair (rep d) x ∈ odd ⁻¹' U := by simpa only [mem_preimage,odd_pair]
  have ht : c ≼ actualDegree (pair (rep d) x) := by rw [hpx]; exact ha.trans hd
  have ho := (below_real _ _).mpr (hr _ hm ht)
  simpa only [h,odd_pair,hpx] using ho

variable {ι : Type} [Fintype ι]

theorem zero_below (d : Degree) : actualDegree (fun _ => false) ≼ d := by
  obtain ⟨y,rfl⟩ := actualDegree_surjective d
  rw [below_real]
  exact Nat.RecursiveIn.zero

omit [Fintype ι] in
theorem zip_exists (s : Finset ι) :
    ∃ (put : (ι → Cantor) → Cantor) (get : Cantor → ι → Cantor),
      Continuous put ∧ Continuous get ∧ (∀ x, ∀ i ∈ s, get (put x) i = x i) ∧
      (∀ x d, (∀ i, actualDegree (x i) ≼ d) → actualDegree (put x) ≼ d) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => false,fun _ _ _ => false,continuous_const,continuous_const,
      by simp, fun _ d _ => zero_below d⟩
  | @insert i s _ ih =>
    obtain ⟨u,v,hu,hv,hg,hd⟩ := ih
    refine ⟨fun x => pair (x i) (u x),fun y j => if j = i then even y else v (odd y) j,
      cont_pair (continuous_apply _) hu,continuous_pi fun j => ?_,?_,?_⟩
    · by_cases hj : j = i
      · simp only [hj,ite_true]; exact cont_even
      · simp only [hj,ite_false]; exact (continuous_apply _).comp (hv.comp cont_odd)
    · intro x j hj
      by_cases he : j = i
      · simp only [he,ite_true,even_pair]
      · simp only [he,ite_false,odd_pair]
        exact hg x j ((Finset.mem_insert.mp hj).resolve_left he)
    · intro x d hx
      rw [← dj_real,dj_below]
      exact ⟨hx i,hd x d hx⟩

theorem high_many (g : (ι → Cantor) → Cantor) (U : Set (ι → Cantor)) (hg : ContinuousOn g U) :
    ∀ᶠ a in high, ∀ d, a ≼ d → ∀ x ∈ U, (∀ i, actualDegree (x i) ≼ d) → actualDegree (g x) ≼ d := by
  obtain ⟨u,v,_,hv,he,hd⟩ := zip_exists (Finset.univ : Finset ι)
  filter_upwards [high_code (g ∘ v) (v ⁻¹' U) (hg.comp hv.continuousOn (fun _ hx => hx))]
    with a ha
  intro d h x hx hy
  have eq : v (u x) = x := funext fun i => he x i (Finset.mem_univ i)
  have hm : u x ∈ v ⁻¹' U := by rw [mem_preimage,eq]; exact hx
  simpa only [Function.comp_apply,eq] using ha d h (u x) hm (hd x d hy)

end PFJ
