import PFJ.Masks
import PFJ.Bridge

noncomputable section
open MeasureTheory Set Filter Function
open scoped Classical Topology
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41 PFJ.Cyclic PFJ.Geo PFJ.Cyclic.Color
namespace PFJ.Tree

variable {k m : ℕ}

def baseTape (q : Degree) (a : Cantor) (u : Grid k) : Cantor :=
  pair (rep q) (pair a (wrap u))

theorem baseTape_degree (q : Degree) (a : Cantor) (u : Grid k) :
    actualDegree (baseTape q a u) = dj q (dj (actualDegree a) (actualDegree (wrap u))) := by
  simp only [baseTape,← dj_real,deg_rep]

def simulator (k : ℕ) (S T : Finset (Fin m)) (get : Cantor → Fin m → Cantor) (x : Cantor) :
    Cantor :=
  let z := get (even (odd (even x)))
  wrap (sample (overlap k S T z) (exclusive k S T z) (stream k (even (even x))) (pos k)
    (unwrap k (odd (odd (even x)))) (odd x))

theorem simulator_cont (k : ℕ) (S T : Finset (Fin m)) (get : Cantor → Fin m → Cantor)
    (hg : Continuous get) : Continuous (simulator k S T get) := by
  have z := hg.comp (cont_even.comp (cont_odd.comp cont_even))
  have hs := sample_cont (pos k) ((overlap_cont S T).comp z) ((exclusive_cont S T).comp z)
    ((stream_cont (k := k)).comp (cont_even.comp cont_even))
    (unwrap_cont.comp (cont_odd.comp (cont_odd.comp cont_even))) cont_odd
  exact wrap_cont.comp hs

theorem simulation (k : ℕ) (S T : Finset (Fin m)) (get : Cantor → Fin m → Cantor)
    (hg : Continuous get) :
    ∀ᶠ a in high, ∀ q, a ≼ q → ∀ β : Cantor, (rep q = β ∨ S.card < k) →
      ∀ (addr : Cantor) (u : Grid k) (r : Cantor),
      Martin.Computability.Reduces
        (wrap (sample (overlap k S T (get addr)) (exclusive k S T (get addr))
          (stream k β) (pos k) u r))
        (Martin.Computability.join (baseTape q addr u) r) := by
  filter_upwards [high_code _ univ (simulator_cont k S T get hg).continuousOn] with a ha
  intro q haq β hβ addr u r
  have hc : ∀ e, (∀ i, Color.union (overlap k S T (get addr)) (exclusive k S T (get addr)) e i =
      true) → stream k β e = stream k (rep q) e := by
    rw [left_mask]
    intro e he
    rcases hβ with rfl|h
    · rfl
    · have hn := full_card (sel S (get addr)) e he
      rw [Fintype.card_coe] at hn
      omega
  rw [kh_reduce,kh_pair,← below_real,sample_congr _ _ _ _ _ _ _ hc]
  let x := pair (baseTape q addr u) r
  have hax : a ≼ actualDegree x := by
    unfold x
    rw [← dj_real,baseTape_degree]
    exact (haq.trans (le_dj_left _ _)).trans (le_dj_left _ _)
  simpa only [simulator,x,baseTape,even_pair,odd_pair,unwrap_wrap] using
    ha _ hax x (mem_univ _) (Below.refl _)

end PFJ.Tree
