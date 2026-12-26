import IU931Forward
import IUAnalyticBairePullback

/-! Grebík §7, second claim, using Miller's Lemma 4.5 with the refined
edge hypothesis. Flips in a free row act directly on the pair space. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Function Filter TopologicalSpace Topology MeasureTheory CubeTrace
open JPCube (Cantor)
open scoped Topology

universe u w

/-- Miller's Dᵢ,ꜰ with the relative topology. -/
def fixedDifference (i : ℕ) (F : Set (ℕ × ℕ)) : Set (Grid × Grid) :=
  {p | ∀ e : ℕ × ℕ, (e.1 < i ∧ p.1 e.1 e.2 ≠ p.2 e.1 e.2) ↔ e ∈ F}

theorem fixedDifference_closed (i : ℕ) (F : Set (ℕ × ℕ)) :
    IsClosed (fixedDifference i F) := by
  unfold fixedDifference
  rw [ofPred_forall]
  apply isClosed_iInter
  intro e
  let f (p : Grid × Grid) := (p.1 e.1 e.2, p.2 e.1 e.2)
  have cf : Continuous f :=
    ((continuous_apply e.2).comp ((continuous_apply e.1).comp continuous_fst)).prodMk
      ((continuous_apply e.2).comp ((continuous_apply e.1).comp continuous_snd))
  exact (isClosed_discrete {b : Bool × Bool | (e.1 < i ∧ b.1 ≠ b.2) ↔ e ∈ F}).preimage cf

private def toggle (i j : ℕ) (c : Grid) : Grid :=
  fun a b => if a = i ∧ b = j then !(c a b) else c a b

private theorem continuous_toggle (i j : ℕ) : Continuous (toggle i j) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  have h : Continuous (fun c : Grid => c a b) :=
    (continuous_apply b).comp (continuous_apply a)
  by_cases he : a = i ∧ b = j
  · simp only [toggle, ite_eq_left he]
    exact (continuous_of_discreteTopology (f := Bool.not)).comp h
  · simp only [toggle, ite_eq_right he]
    exact h

variable {i : ℕ} {F : Set (ℕ × ℕ)}

private def switch (j : ℕ) (p : fixedDifference i F) : fixedDifference i F :=
  ⟨(toggle i j p.val.1, p.val.2), by
    intro e
    change (e.1 < i ∧ toggle i j p.val.1 e.1 e.2 ≠ p.val.2 e.1 e.2) ↔ e ∈ F
    rw [← p.property e]
    by_cases h : e.1 < i
    · simp [toggle, h.ne]
    · simp [h]⟩

private def switchHomeo (j : ℕ) : fixedDifference i F ≃ₜ fixedDifference i F := by
  have inv : Involutive (switch (i := i) (F := F) j) := by
    intro p
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change toggle i j (toggle i j p.val.1) = p.val.1
    funext a b
    by_cases he : a = i ∧ b = j <;> simp [toggle, he]
  have cont : Continuous (switch (i := i) (F := F) j) :=
    (((continuous_toggle i j).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  exact ⟨⟨switch j, switch j, inv, inv⟩, cont, cont⟩

private theorem switch_tendsto (p : fixedDifference i F) :
    Tendsto (fun j => switch j p) atTop (𝓝 p) := by
  apply tendsto_subtype_rng.mpr
  have lim : Tendsto (fun j => toggle i j p.val.1) atTop (𝓝 p.val.1) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b =>
      tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop b] with j hj
    simp [toggle, hj.ne]
  exact lim.prodMk_nhds tendsto_const_nhds

/-- Any nonmeager set with the Baire property contains two pairs differing
by just one first-component bit in the free row i. -/
private theorem switch_pair {S : Set (fixedDifference i F)} (hS : BaireMeasurableSet S)
    (hn : ¬IsMeagre S) : ∃ j, ∃ p ∈ S, switch j p ∈ S := by
  let : PolishSpace Bool := inferInstance
  let : PolishSpace Cantor := PolishSpace.mk
  let : PolishSpace Grid := PolishSpace.mk
  let : PolishSpace (fixedDifference i F) := (fixedDifference_closed i F).polishSpace
  obtain ⟨U, op, eq⟩ := hS.residualEq_isOpen
  have hu : U.Nonempty := by
    by_contra h
    apply hn
    dsimp [IsMeagre]
    filter_upwards [eventuallyEqSet_iff.mp eq] with p hp
    exact fun hs => h ⟨p, hp.mp hs⟩
  obtain ⟨p, hp⟩ := hu
  obtain ⟨j, hj⟩ := ((switch_tendsto p).eventually (op.eventually_mem hp)).exists
  let t := switchHomeo (i := i) (F := F) j
  let good := {z | z ∈ S ↔ z ∈ U}
  have hg : good ∈ residual _ := eventuallyEqSet_iff.mp eq
  have hgt : t ⁻¹' good ∈ residual _ :=
    tendsto_residual_of_isOpenMap t.continuous t.isOpenMap hg
  obtain ⟨z, ⟨hz, hzt⟩, ha, hb⟩ := (dense_of_mem_residual (inter_mem hg hgt)).inter_open_nonempty
    (U ∩ t ⁻¹' U) (op.inter (op.preimage t.continuous)) ⟨p, hp, hj⟩
  exact ⟨j, z, ha.mpr hz, hb.mpr hzt⟩

variable {G : Type w} [Group G] {X : Type u} [MulAction G X]
  {k : ℕ → ℕ} {V : ℕ → Set G} {φ : Cantor → X}

private theorem switch_forbidden (hk : ∀ a, {n | k n = a}.Infinite)
    (edge : refinedEdges k V φ) (j : ℕ) (p : fixedDifference i F) :
    let a := readRows k p.val.1
    let b := readRows k (switch j p).val.1
    ¬ move (V (i+1)) (φ a) (φ b) ∨ ¬ move (V (i+1)) (φ b) (φ a) := by
  obtain ⟨n, en⟩ := (occurrence_bijective hk).surjective (i,j)
  have kn : k n = i := congrArg Prod.fst en
  have on' : occurrence k n = j := congrArg Prod.snd en
  let a := readRows k p.val.1
  let b := readRows k (switch j p).val.1
  have bit : b n = !(a n) := by simp [a, b, switch, readRows, toggle, kn, on']
  have same (m) (hm : m ≠ n) : a m = b m := by
    have ne : ¬ (k m = i ∧ occurrence k m = j) :=
      fun h => hm ((occurrence_bijective hk).injective ((Prod.ext h.1 h.2).trans en.symm))
    simp only [a, b, switch, readRows, toggle, ite_eq_right ne]
  rw [show V (i+1) = V (k n+1) by rw [kn]]
  cases h : a n
  · exact Or.inl (edge n a b h (by simp [bit, h]) same).2
  · exact Or.inr (edge n b a (by simp [bit, h]) h (fun m hm => (same m hm).symm)).2

variable [TopologicalSpace G] [PolishSpace G] [TopologicalSpace X] [T2Space X]
  [ContinuousSMul G X]

/-- Baire regularity of the local action relation along two continuous maps. -/
theorem move_baire {P : Type*} [TopologicalSpace P] [PolishSpace P] {a b : P → X}
    (ha : Continuous a) (hb : Continuous b) {W : Set G} (hw : IsOpen W) :
    BaireMeasurableSet {p | move W (a p) (b p)} := by
  let Z := {p : P × G | p.2 • a p.1 = b p.1}
  have cz : IsClosed Z :=
    isClosed_eq (continuous_snd.smul (ha.comp continuous_fst)) (hb.comp continuous_fst)
  let : PolishSpace Z := cz.polishSpace
  let D := {z : Z | z.val.2 ∈ W}
  have od : IsOpen D := hw.preimage (continuous_snd.comp continuous_subtype_val)
  have eq : {p | move W (a p) (b p)} = (fun z : Z => z.val.1) '' D := by
    ext p
    constructor
    · rintro ⟨g, hg, eg⟩
      exact ⟨⟨(p,g), eg⟩, hg, rfl⟩
    · rintro ⟨⟨⟨p,g⟩, eg⟩, hg, rfl⟩
      exact ⟨g, hg, eg⟩
  rw [eq]
  exact Chapter4.AnalyticBaire.analytic_baire
    (od.analyticSet_image (continuous_fst.comp continuous_subtype_val))

/-- One small open set of possible transporters cannot cover a
nonmeager family of pairs. -/
theorem small_move_meagre (hk : ∀ a, {n | k n = a}.Infinite)
    (cont : Continuous φ) (edge : refinedEdges k V φ)
    (F : Set (ℕ × ℕ)) {W : Set G} (hw : IsOpen W)
    (small : ∀ g ∈ W, ∀ h ∈ W, h⁻¹ * g ∈ V (i+1)) :
    IsMeagre {p : fixedDifference i F | move W
      (φ (readRows k p.val.1)) (φ (readRows k p.val.2))} := by
  let : PolishSpace Bool := inferInstance
  let : PolishSpace Cantor := PolishSpace.mk
  let : PolishSpace Grid := PolishSpace.mk
  let : PolishSpace (fixedDifference i F) := (fixedDifference_closed i F).polishSpace
  have c := cont.comp (continuous_readRows k)
  by_contra hn
  obtain ⟨j, p, ⟨g, hg, eg⟩, ⟨h, hh, eh⟩⟩ := switch_pair
    (move_baire (c.comp (continuous_fst.comp continuous_subtype_val))
      (c.comp (continuous_snd.comp continuous_subtype_val)) hw) hn
  have eq : g • φ (readRows k p.val.1) = h • φ (readRows k (switch j p).val.1) :=
    eg.trans eh.symm
  rcases switch_forbidden hk edge j p with h₁ | h₂
  · exact h₁ ⟨h⁻¹ * g, small g hg h hh, by rw [mul_smul, eq, inv_smul_smul]⟩
  · exact h₂ ⟨g⁻¹ * h, small h hh g hg, by rw [mul_smul, ← eq, inv_smul_smul]⟩

/-- On each relative pair space the pullback orbit relation is meager.
The proof works for every prescribed lower-row pattern, including all
finite F ⊆ {0,…,i−1} × ℕ used in Miller 3.6. -/
theorem grebik_pair_meagre [IsTopologicalGroup G]
    (hk : ∀ a, {n | k n = a}.Infinite) (cont : Continuous φ)
    (edge : refinedEdges k V φ) (hV : ∀ j, V j ∈ 𝓝 (1 : G))
    (i : ℕ) (F : Set (ℕ × ℕ)) :
    IsMeagre {p : fixedDifference i F | orbitRel G
      (φ (readRows k p.val.1)) (φ (readRows k p.val.2))} := by
  let C := {W ∈ countableBasis G | ∀ g ∈ W, ∀ h ∈ W, h⁻¹ * g ∈ V (i+1)}
  have cc : C.Countable := (countable_countableBasis G).mono fun _ h => h.1
  have cover (g : G) : ∃ W ∈ C, g ∈ W := by
    obtain ⟨U, sub, op, e⟩ := mem_nhds_iff.mp (hV (i+1))
    have op' : IsOpen {p : G × G | p.2⁻¹ * p.1 ∈ U} :=
      op.preimage (continuous_snd.inv.mul continuous_fst)
    obtain ⟨D, E, od, oe, hd, he, de⟩ := isOpen_prod_iff.mp op' g g
      (show g⁻¹ * g ∈ U by rwa [inv_mul_cancel])
    obtain ⟨W, hw, gw, ww⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open
      (show g ∈ D ∩ E from ⟨hd, he⟩) (od.inter oe)
    exact ⟨W, ⟨hw, fun x hx y hy => sub (de (show (x,y) ∈ D ×ˢ E from
      ⟨(ww hx).1, (ww hy).2⟩))⟩, gw⟩
  have hm (W : Set G) (h : W ∈ C) :
      IsMeagre {p : fixedDifference i F | move W
        (φ (readRows k p.val.1)) (φ (readRows k p.val.2))} :=
    small_move_meagre hk cont edge F ((isBasis_countableBasis G).isOpen h.1) h.2
  apply (isMeagre_biUnion cc hm).mono
  rintro p ⟨g, hg⟩
  obtain ⟨W, hw, gw⟩ := cover g
  exact mem_iUnion₂.mpr ⟨W, hw, g, gw, hg⟩

end InvariantsUniversality.ProductsAndOrbit931
