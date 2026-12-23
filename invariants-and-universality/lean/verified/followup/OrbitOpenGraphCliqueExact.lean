module
public import CountablyColorSmallExact

@[expose] public section
open Set Filter Function Metric
open scoped Topology Classical
universe u
namespace IU.CompactDynamics
noncomputable section

structure OrbitOpenPatch (X : Type u) [TopologicalSpace X] where
  carrier : Set X
  open_carrier : IsOpen carrier
  nonempty_carrier : carrier.Nonempty

variable {X : Type u} [MetricSpace X]

structure OrbitPatchSplit (R : X → X → Prop) (P : OrbitOpenPatch X) (ε : ℝ) where
  children : Bool → OrbitOpenPatch X
  nest : ∀ b, closure (children b).carrier ⊆ P.carrier
  diameter : ∀ b, Metric.ediam (children b).carrier ≤ ENNReal.ofReal ε
  across : ∀ a b, a ≠ b → ∀ x ∈ closure (children a).carrier,
    ∀ y ∈ closure (children b).carrier, R x y

theorem patchSplit_exists (R : X → X → Prop) (hopen : IsOpen {p : X × X | R p.1 p.2})
    (hsym : (∀ ⦃x y : X⦄, R x y → R y x)) {P : OrbitOpenPatch X} {x y : X}
    (hx : x ∈ P.carrier) (hy : y ∈ P.carrier) (hr : R x y)
    (ε : ℝ) (hε : 0 < ε) : Nonempty (OrbitPatchSplit R P ε) := by
  obtain ⟨a,ha,haP⟩ := Metric.isOpen_iff.mp P.open_carrier x hx
  obtain ⟨b,hb,hbP⟩ := Metric.isOpen_iff.mp P.open_carrier y hy
  obtain ⟨c,hc,hcR⟩ := Metric.isOpen_iff.mp hopen (x,y) hr
  let t := min ε (min a (min b c)) / 4
  have hpos : 0 < t := by dsimp [t]; positivity
  have hta : t < a := by
    have : min ε (min a (min b c)) ≤ a := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [t]; linarith
  have htb : t < b := by
    have : min ε (min a (min b c)) ≤ b :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp [t]; linarith
  have htc : t < c := by
    have : min ε (min a (min b c)) ≤ c :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    dsimp [t]; linarith
  have htε : 2*t ≤ ε := by
    have := min_le_left ε (min a (min b c))
    dsimp [t]; linarith
  let Q (z : X) : OrbitOpenPatch X := ⟨ball z t,isOpen_ball,⟨z,mem_ball_self hpos⟩⟩
  have hd (z : X) : ediam (Q z).carrier ≤ ENNReal.ofReal ε := by
    apply ediam_le_iff.mpr
    intro u hu v hv
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hu' : dist u z < t := hu
    have hv' : dist v z < t := hv
    linarith [dist_triangle_right u v z]
  have hedge {u v : X} (hu : u ∈ closure (Q x).carrier) (hv : v ∈ closure (Q y).carrier) :
      R u v := by
    have hz : (u,v) ∈ ball (x,y) c := by
      change max (dist u x) (dist v y) < c
      exact max_lt ((closure_ball_subset_closedBall hu).trans_lt htc)
        ((closure_ball_subset_closedBall hv).trans_lt htc)
    exact hcR hz
  let M (z : Bool) := if z then Q y else Q x
  refine ⟨⟨M,?_,?_,?_⟩⟩
  · intro z u hu
    cases z
    · exact haP ((closure_ball_subset_closedBall hu).trans_lt hta)
    · exact hbP ((closure_ball_subset_closedBall hu).trans_lt htb)
  · intro z
    cases z
    · exact hd x
    · exact hd y
  · intro i j h u hu v hv
    cases i <;> cases j
    · exact (h rfl).elim
    · exact hedge hu hv
    · exact hsym (hedge hv hu)
    · exact (h rfl).elim

def cliquePatch (R : X → X → Prop)
    (S : ∀ (P : OrbitOpenPatch X) (n : ℕ), OrbitPatchSplit R P (orbitScale (n+1)))
    (P : OrbitOpenPatch X) : List Bool → OrbitOpenPatch X
  | [] => P
  | b::q => (S (cliquePatch R S P q) q.length).children b

theorem graph_perfect_clique [CompleteSpace X] [Nonempty X]
    (R : X → X → Prop) (hopen : IsOpen {p : X × X | R p.1 p.2}) (hsym : (∀ ⦃x y : X⦄, R x y → R y x))
    (hedge : ∀ P : OrbitOpenPatch X, ∃ x ∈ P.carrier, ∃ y ∈ P.carrier, R x y) :
    ∃ f : CantorAlphabet → X, Continuous f ∧
      ∀ a b : CantorAlphabet, a ≠ b → R (f a) (f b) := by
  have he (P : OrbitOpenPatch X) (n : ℕ) : Nonempty (OrbitPatchSplit R P (orbitScale (n+1))) := by
    obtain ⟨x,hx,y,hy,h⟩ := hedge P
    exact patchSplit_exists R hopen hsym hx hy h _ (orbitScale_pos _)
  let S (P : OrbitOpenPatch X) (n : ℕ) := (he P n).some
  let P : OrbitOpenPatch X := ⟨Set.univ,isOpen_univ,Set.univ_nonempty⟩
  let A (q : List Bool) := (cliquePatch R S P q).carrier
  have hanti : CantorScheme.ClosureAntitone A := fun q b => (S (cliquePatch R S P q) q.length).nest b
  have hdiam : CantorScheme.VanishingDiam A := by
    intro b
    have hl : Tendsto (fun n => ENNReal.ofReal (orbitScale n)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal tendsto_orbitScale
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ n =>
      simpa only [PiNat.res_succ,A,cliquePatch,PiNat.res_length] using
        (S (cliquePatch R S P (PiNat.res b n)) (PiNat.res b n).length).diameter (b n)
  have hfull := hanti.map_of_vanishingDiam hdiam (fun q => (cliquePatch R S P q).nonempty_carrier)
  let j (b : CantorAlphabet) : (CantorScheme.inducedMap A).1 := ⟨b,hfull ▸ Set.mem_univ b⟩
  refine ⟨fun b => (CantorScheme.inducedMap A).2 (j b),hdiam.map_continuous.comp
    (continuous_id.subtype_mk _),?_⟩
  intro x y hxy
  let n := PiNat.firstDiff x y
  have hn : x n ≠ y n := PiNat.apply_firstDiff_ne hxy
  have hprefix : PiNat.res x n = PiNat.res y n :=
    PiNat.res_eq_res.mpr (fun _ hm => PiNat.apply_eq_of_lt_firstDiff hm)
  have ha := CantorScheme.map_mem (j x) (n+1)
  have hb := CantorScheme.map_mem (j y) (n+1)
  change (CantorScheme.inducedMap A).2 (j x) ∈ A (x n :: PiNat.res x n) at ha
  change (CantorScheme.inducedMap A).2 (j y) ∈ A (y n :: PiNat.res y n) at hb
  rw [← hprefix] at hb
  exact (S (cliquePatch R S P (PiNat.res x n)) (PiNat.res x n).length).across (x n) (y n) hn
    _ (subset_closure ha) _ (subset_closure hb)

theorem nonColorSmall_open_graph_cantor [CompleteSpace X] [SecondCountableTopology X]
    (R : X → X → Prop) (hopen : IsOpen {p : X × X | R p.1 p.2}) (hsym : (∀ ⦃x y : X⦄, R x y → R y x))
    (hbig : ¬ColorSmall R Set.univ) :
    ∃ f : CantorAlphabet → X, Continuous f ∧
      ∀ a b : CantorAlphabet, a ≠ b → R (f a) (f b) := by
  let Y := graphRemainder R
  let _ : Nonempty Y := (graphRemainder_nonempty R hbig).to_subtype
  let _ : CompleteSpace Y := (graphRemainder_isClosed R).completeSpace_coe
  let W (x y : Y) := R x.val y.val
  have hW : IsOpen {p : Y × Y | W p.1 p.2} := hopen.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨f,hf,hf'⟩ := graph_perfect_clique W hW (fun _ _ h => hsym h)
    (fun P => graphRemainder_patch_has_edge R P.open_carrier P.nonempty_carrier)
  exact ⟨Subtype.val ∘ f,continuous_subtype_val.comp hf,hf'⟩

#print axioms nonColorSmall_open_graph_cantor
end
end IU.CompactDynamics
