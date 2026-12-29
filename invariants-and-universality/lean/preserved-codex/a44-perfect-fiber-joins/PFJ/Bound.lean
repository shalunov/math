import PFJ.Game

noncomputable section
open MeasureTheory Set Filter
open scoped Classical Topology
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41

namespace PFJ.Game

variable {f : Cantor → Cantor}

theorem no_first (hi : Inv f) (hs : OnCone (Stable (induced f))) (σ : Hist → M)
    (win : ∀ x y : Moves, (∀ n, x n = σ (List.ofFn fun i : Fin n => (x i, y i))) →
      (x,y) ∈ payoff f) : False := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨c,hc⟩ := relative_code _ Set.univ (first_continuous σ).continuousOn
  let p := dj s c
  let Y (r : Cantor) := pair (rep p) r
  let R (z : Cantor) : Set Cantor := {r | ∀ n, z (first (reply σ (Y r)) n).2 = Y r n}
  have hr (z : Cantor) : (R z).Subsingleton := by
    intro r hu t hv
    have he : Y r = Y t := unique_reply σ z _ _ hu hv
    simpa only [Y,odd_pair] using congrArg odd he
  have hu : (⋃ z ∈ {z | ActualTuringLe z (rep (induced f p))}, R z).Countable :=
    (lowerTapes_countable _).biUnion fun z _ => (hr z).countable
  have hgood := hs p (le_dj_left _ _)
  have hzero := hu.measure_zero Martin.fairCoin
  obtain ⟨r,hstable,hn⟩ := (Filter.Eventually.and hgood (ae_iff.mpr
    (show Martin.fairCoin {r | ¬ r ∉ ⋃ z ∈ {z | ActualTuringLe z (rep (induced f p))}, R z} = 0
      by simpa only [not_not,Set.ofPred_mem_eq] using hzero))).exists
  let q := reply σ (Y r)
  have hq : (first q, second q) ∈ payoff f := win _ _ (by
    intro n
    rw [← hist_eq q]
    rfl)
  obtain ⟨z,hz,hz'⟩ := hq
  have hY : actualDegree (Y r) = dj p (actualDegree r) := by
    rw [show Y r = pair (rep p) r from rfl,← dj_real,deg_rep]
  have hy : c ≼ actualDegree (Y r) := hY.symm ▸ (le_dj_right s c).trans (le_dj_left p _)
  have hx : ActualTuringLe (bits (first q)) (Y r) := hc _ (Set.mem_univ _) hy
  have hp : actualDegree (pair (bits (first q)) (bits (second q))) = actualDegree (Y r) :=
    (actualDegree_eq_iff _ _).mpr ⟨pairLE hx (ActualTuringLe.refl _),pairR _ _⟩
  have hF : actualDegree (f (pair (bits (first q)) (bits (second q)))) = induced f p := by
    rw [← induced_real hi,hp,hY]
    exact hstable
  have hle : ActualTuringLe z (rep (induced f p)) := hz.trans (eq_le (hF.trans (deg_rep _).symm))
  exact hn (Set.mem_iUnion₂.mpr ⟨z,hle,hz'⟩)

abbrev Strategy := Hist → M → M
def exception (τ : Strategy) (p : Hist × Bool) : Cantor := fun n => !(τ p.1 (p.2,n)).1

def hit (τ : Strategy) (h : Hist) (b : Bool) (z : Cantor) (n : ℕ) : Prop :=
  (τ h (b,n)).1 = z n

theorem hit_exists {τ : Strategy} {z : Cantor} (hz : z ∉ range (exception τ)) (h : Hist) (b : Bool) :
    ∃ n, hit τ h b z n := by
  by_contra hn
  apply hz
  refine ⟨(h,b),?_⟩
  funext n
  have hne : (τ h (b,n)).1 ≠ z n := fun he => hn ⟨n,he⟩
  change (!(τ h (b,n)).1) = z n
  cases h₁ : (τ h (b,n)).1 <;> cases h₂ : z n <;> simp_all

def query (τ : Strategy) (h : Hist) (b : Bool) (z : Cantor) : ℕ :=
  if e : ∃ n, hit τ h b z n then Nat.find e else 0

theorem query_near (τ : Strategy) (h : Hist) (b : Bool) (z : Cantor)
    (hz : z ∉ range (exception τ)) :
    ∀ᶠ w in 𝓝 z, query τ h b w = query τ h b z := by
  have e := hit_exists hz h b
  let j := Nat.find e
  have nh : ∀ᶠ w in 𝓝 z, ∀ i ∈ Finset.range (j+1), w i = z i :=
    (eventually_all_finset _).mpr (fun i _ => bit_near z i)
  filter_upwards [nh] with w hw
  have hje : hit τ h b w j :=
    (Nat.find_spec e : hit τ h b z j).trans (hw j (Finset.mem_range.mpr (Nat.lt_succ_self _))).symm
  have ew : ∃ i, hit τ h b w i := ⟨j,hje⟩
  have hj : Nat.find ew ≤ j := Nat.find_min' ew hje
  have hzi : hit τ h b z (Nat.find ew) := (Nat.find_spec ew : hit τ h b w _).trans
    (hw _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  rw [query,dite_eq_left ew,query,dite_eq_left e]
  exact Nat.le_antisymm hj (Nat.find_min' e hzi)

def forceStep (τ : Strategy) (t : Cantor) : Step := fun n h =>
  let m : M := (even t n,query τ h (even t n) (odd t))
  (m,τ h m)

def forced (τ : Strategy) (t : Cantor) := bits (second (forceStep τ t))

theorem forced_continuous (τ : Strategy) :
    ContinuousOn (forced τ) {t | odd t ∉ range (exception τ)} := by
  intro t ht
  have near : ∀ n h, ∀ᶠ u in 𝓝 t, forceStep τ u n h = forceStep τ t n h := by
    intro n h
    have ho : Tendsto odd (𝓝 t) (𝓝 (odd t)) := cont_odd.continuousAt
    filter_upwards [bit_near t (2*n), ho.eventually (query_near τ h (even t n) (odd t) ht)]
      with u hu hq
    have he : even u n = even t n := hu
    simp only [forceStep,he,hq]
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_pi.mpr fun n => ?_
  rw [ContinuousAt,nhds_discrete Bool,tendsto_pure]
  exact (move_near _ _ near n).mono fun _ he => congrArg (fun p => p.2.1) he

theorem second_bound (hi : Inv f) (τ : Strategy)
    (win : ∀ x y : Moves, (∀ n, y n = τ (List.ofFn fun i : Fin n => (x i, y i)) (x n)) →
      (x,y) ∉ payoff f) : ∃ s, Bound (induced f) s := by
  obtain ⟨c,hc⟩ := relative_code _ _ (forced_continuous τ)
  obtain ⟨d,hd⟩ := directed (range (actualDegree ∘ exception τ)) (countable_range _)
  refine ⟨dj c d,?_⟩
  intro a ha b hb hf
  obtain ⟨x,rfl⟩ := actualDegree_surjective a
  obtain ⟨z,rfl⟩ := actualDegree_surjective b
  by_contra hn
  have hz : z ∉ range (exception τ) := by
    rintro ⟨p,rfl⟩
    exact hn ((hd _ (Set.mem_range_self (f := actualDegree ∘ exception τ) p)).trans (le_dj_right _ _))
  let t := pair x z
  have he : even t = x := even_pair x z
  have ho : odd t = z := odd_pair x z
  have heq : actualDegree t = actualDegree x :=
    (actualDegree_eq_iff _ _).mpr ⟨pairLE (ActualTuringLe.refl x) ((below_real _ _).mp hb),pairL _ _⟩
  have hct : c ≼ actualDegree t := by rw [heq]; exact (dj_below.mp ha).1
  have hy : ActualTuringLe (forced τ t) x :=
    (hc t (show odd t ∉ range (exception τ) by rw [ho]; exact hz) hct).trans (eq_le heq)
  let q := forceStep τ t
  have hw : (first q,second q) ∉ payoff f := win _ _ (by
    intro n
    rw [← hist_eq q]
    rfl)
  have hx : bits (first q) = x := he
  have hp : actualDegree (pair (bits (first q)) (bits (second q))) = actualDegree x := by
    rw [hx]
    exact (actualDegree_eq_iff _ _).mpr ⟨pairLE (ActualTuringLe.refl _) hy, pairL _ _⟩
  apply hw
  refine ⟨z,?_,?_⟩
  · rw [← below_real,← induced_real hi,hp]
    exact hf
  · intro n
    let r := history q n
    let b := even t n
    have hj : hit τ r b z (query τ r b z) := by
      rw [query,dite_eq_left (hit_exists hz r b)]
      exact Nat.find_spec _
    change z (query τ r b (odd t)) = (τ r (b,query τ r b (odd t))).1
    rw [ho]
    exact hj.symm

end PFJ.Game

namespace PFJ

theorem common_bound {f : Cantor → Cantor} (hf : Measurable f) (hi : Inv f)
    (hs : OnCone (Stable (induced f))) : ∃ s, Bound (induced f) s := by
  rcases gameDet Game.M (Game.payoff f) (Game.payoff_borel hf) with ⟨σ,hσ⟩|⟨τ,hτ⟩
  · exact (Game.no_first hi hs σ hσ).elim
  · exact Game.second_bound hi τ hτ

end PFJ
