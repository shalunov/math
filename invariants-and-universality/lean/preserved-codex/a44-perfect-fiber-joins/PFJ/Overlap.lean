import PFJ.Sampler
import PFJ.Coding

noncomputable section
open MeasureTheory Set Filter Function
open scoped Classical Topology
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41 PFJ.Cyclic PFJ.Geo PFJ.Cyclic.Color

namespace PFJ.Tree
variable {k m : ℕ}

theorem masked_merge {β : Cantor} (S : Finset (Fin m)) (z : Fin m → Cantor) (w : Labels k β) :
    masked (seen k S z) w = merge k (branch (raw w) ∘ sel S z) := (merge_obs _ _).symm

theorem high_shared (k : ℕ) (S T : Finset (Fin m)) :
    ∀ᶠ a in high, ∀ q, a ≼ q → ∀ β : Cantor, ∀ w : Labels k β, ∀ z : Fin m → Cantor,
    Injective z → actualDegree (wrap (masked (overlap k S T z) w)) ≼
      face q ((S ∩ T).image (branch (raw w) ∘ z)) := by
  let g := fun x : ↥(S ∩ T) → Cantor => wrap (merge k x)
  have hc : Continuous g := wrap_cont.comp merge_cont
  filter_upwards [high_many g univ hc.continuousOn,finite_repairs k] with a ha hr
  intro q hq β w z hz
  apply hr _ (hq.trans (le_face _ _)) _ (masked (seen k (S ∩ T) z) w)
  · filter_upwards [eventual_overlap (k := k) S T hz] with e he
    funext i
    simp only [masked,he]
  · rw [masked_merge]
    exact ha _ (hq.trans (le_face _ _)) (branch (raw w) ∘ sel (S ∩ T) z) (mem_univ _)
      (fun i => selected_le (S := S ∩ T) (x := branch (raw w) ∘ z) q i)

theorem high_get (get : Cantor → Fin m → Cantor) (hg : Continuous get) :
    ∀ᶠ a in high, ∀ d, a ≼ d → ∀ u, actualDegree u ≼ d →
      ∀ i, actualDegree (get u i) ≼ d := by
  have h : ∀ᶠ a in high, ∀ i, ∀ d, a ≼ d → ∀ u, actualDegree u ≼ d →
      actualDegree (get u i) ≼ d := by
    refine eventually_countable_forall.mpr fun i => ?_
    filter_upwards [high_code _ univ ((continuous_apply i).comp hg).continuousOn] with a ha
    exact fun d hd u hu => ha d hd u (mem_univ _) hu
  exact h.mono fun _ ha d hd u hu i => ha i d hd u hu

theorem high_face_access (k : ℕ) (get : Cantor → Fin m → Cantor) (hg : Continuous get) :
    ∀ᶠ a in high, ∀ q, a ≼ q → ∀ (S : Finset (Fin m)) (β : Cantor)
      (w : Labels k β) (z : Fin m → Cantor) (addr : Cantor), get addr = z → ∀ v : Grid k,
      face q (S.image (branch (raw w) ∘ z)) ≼
        actualDegree (Martin.Computability.join (baseTape q addr v) (wrap (masked (seen k S z) w))) := by
  filter_upwards [high_get get hg,high_read k] with a ha hr
  intro q hq S β w z addr haddr v
  rw [kh_pair,← dj_real,baseTape_degree]
  let W := masked (seen k S z) w
  let d := dj (dj q (dj (actualDegree addr) (actualDegree (wrap v)))) (actualDegree (wrap W))
  have hd : q ≼ d := (le_dj_left _ _).trans (le_dj_left _ _)
  have hu : actualDegree addr ≼ d :=
    ((le_dj_left _ _).trans (le_dj_right _ _)).trans (le_dj_left _ _)
  apply selected_below hd
  intro i
  have hz : actualDegree (z i) ≼ d := haddr ▸ ha d (hq.trans hd) addr hu i
  have heq : branch W (z i) = branch (raw w) (z i) := by
    unfold W
    rw [masked_merge]
    exact restrict_branch _ _ i
  change actualDegree (branch (raw w) (z i)) ≼ d
  rw [← heq]
  exact hr d (hq.trans hd) W _ (le_dj_right _ _) hz

end PFJ.Tree
