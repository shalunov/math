import IU931TransportLimit
import IUTailTurbulenceActualFusionStock
import IURelationalModelPermutationStock
import IU911Structures
import JPCube

/-! Uniformly small single-bit changes and the tall-ideal obstruction. -/
namespace InvariantsUniversality.ProductsAndOrbit931

open Set Filter Function Topology
open JPCube (Cantor)
open MarkedFreeze.Submeasure MarkedFreeze.ClosedBankErgodicity
open MarkedFreeze.TailTurbulence BorelCategory PolishPermutation
open scoped ENNReal

universe u w

variable {G : Type w} [Group G] [MetricSpace G] {X : Type u} [MulAction G X]

/-- Only finite changes are tested, including the empty change. -/
private noncomputable def changeCost (G : Type w) [Group G] [MetricSpace G] [MulAction G X]
    (ψ : Cantor → X) (s : Set ℕ) : ℝ≥0∞ :=
  ⨆ x : Cantor, ⨆ y : Cantor, ⨆ (_ : {i | x i ≠ y i}.Finite), ⨆ (_ : {i | x i ≠ y i} ⊆ s),
    transportDist G (ψ x) (ψ y)

private theorem change_le {ψ : Cantor → X} {s : Set ℕ} {x y : Cantor}
    (fin : {i | x i ≠ y i}.Finite) (sub : {i | x i ≠ y i} ⊆ s) :
    transportDist G (ψ x) (ψ y) ≤ changeCost G ψ s :=
  le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le fin (le_iSup_of_le sub le_rfl)))

private theorem cost_le {ψ : Cantor → X} {s : Set ℕ} {r : ℝ≥0∞}
    (h : ∀ x y : Cantor, {i | x i ≠ y i}.Finite → {i | x i ≠ y i} ⊆ s →
      transportDist G (ψ x) (ψ y) ≤ r) : changeCost G ψ s ≤ r :=
  iSup_le fun x => iSup_le fun y => iSup_le fun fin => iSup_le fun sub => h x y fin sub

private noncomputable def transportMass
    (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b) (ψ : Cantor → X) : RawSubmeasure where
  mass := changeCost G ψ
  empty := by
    refine le_antisymm (cost_le ?_) bot_le
    intro x y _ sub
    have e : x = y := funext fun i => by_contra fun h => sub (show i ∈ {j | x j ≠ y j} from h)
    rw [e, transport_self]
  mono := fun _ _ h => cost_le fun _ _ fin sub => change_le fin (sub.trans h)
  subadd := by
    classical
    intro s t
    refine cost_le fun x y fin sub => ?_
    let z : Cantor := fun i => if i ∈ s then y i else x i
    have left : {i | x i ≠ z i} ⊆ {i | x i ≠ y i} ∩ s := by
      intro i hi
      have is : i ∈ s := by_contra fun h => hi (ite_eq_right h).symm
      exact ⟨fun eq => hi (eq.trans (ite_eq_left is).symm), is⟩
    have right : {i | z i ≠ y i} ⊆ {i | x i ≠ y i} ∩ t := by
      intro i hi
      have ns : i ∉ s := fun h => hi (ite_eq_left h)
      have ne : x i ≠ y i := fun eq => hi ((ite_eq_right ns).trans eq)
      exact ⟨ne, (sub ne).resolve_left ns⟩
    exact (transport_triangle ri (ψ x) (ψ z) (ψ y)).trans
      (add_le_add (change_le (fin.subset (left.trans inter_subset_left)) (left.trans inter_subset_right))
        (change_le (fin.subset (right.trans inter_subset_left)) (right.trans inter_subset_right)))
  lower := by
    intro s c h
    refine cost_le fun x y fin sub => ?_
    obtain ⟨n, bound⟩ := fin.bddAbove
    exact (change_le (s := s ∩ Iio (n+1)) fin (fun i hi => ⟨sub hi, Nat.lt_succ_of_le (bound hi)⟩)).trans (h (n+1))

private theorem singleton_bound {ψ : Cantor → X} {n : ℕ} {ε : ℝ≥0∞}
    (h : ∀ b, transportDist G (ψ b) (ψ (JPCube.flip {n} b)) < ε) :
    changeCost G ψ {n} ≤ ε := by
  refine cost_le fun x y _ sub => ?_
  by_cases atn : y n = x n
  · have eq : y = x := by
      funext i
      by_contra ne
      have e : i = n := sub (Ne.symm ne)
      exact ne (e.symm ▸ atn)
    rw [eq, transport_self]
    exact bot_le
  · have eq : y = JPCube.flip {n} x := by
      funext i
      by_cases e : i = n
      · subst i
        simpa [JPCube.flip] using Bool.eq_not_of_ne atn
      · have xy : y i = x i := by_contra fun ne => e (sub (Ne.symm ne))
        simp [JPCube.flip, e, xy]
    rw [eq]
    exact (h x).le

private theorem regularized_small (P : RawSubmeasure)
    (sm : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, P.mass {n} ≤ ε) (S : Set ℕ) :
    SingletonTailSmall (regularize P) S := by
  intro ε pos
  have h : ∀ᶠ n in atTop, (regularize P).mass {n} < ε := by
    have q := half_pos pos
    filter_upwards [sm (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr q),
      atomMass_tail_limit.eventually (gt_mem_nhds q)] with n single tail
    have ca : P.cap {n} ≤ ε / 2 := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left _ 1).trans single)
      rwa [ENNReal.toReal_ofReal q.le] at h
    have atn : atomMass {n} < ε / 2 :=
      (atomMass_mono (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl))).trans_lt tail
    exact (add_lt_add_of_le_of_lt ca atn).trans_eq (add_halves ε)
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  exact (finite_Iio k).subset fun n hn => lt_of_not_ge fun ge => (hk n ge).not_ge hn.2

private theorem finite_cost (P : RawSubmeasure) {S : Set ℕ} (h : ∀ n ∈ S, P.mass {n} ≤ 1)
    {s : Set ℕ} (fin : s.Finite) (sub : s ⊆ S) : P.mass s < ⊤ := by
  induction s, fin using Set.Finite.induction_on with
  | empty => rw [P.empty]; exact ENNReal.zero_lt_top
  | @insert a s _ _ ih =>
    rw [← singleton_union]
    exact (P.subadd _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(h a (sub (mem_insert _ _))).trans_lt ENNReal.one_lt_top,
        ih ((subset_insert _ _).trans sub)⟩)

/-- Restricting to a cylinder leaves the small-coordinate hypothesis
untouched, and removes any need to assume the initial bits move in orbit. -/
private def tailExtend (N : ℕ) (x : TailBits (Ici N)) : Cantor :=
  fun i => if h : N ≤ i then x ⟨i, h⟩ else false

private theorem tailExtend_maps (N : ℕ) :
    Continuous (tailExtend N) ∧ IsOpenMap (tailExtend N) := by
  constructor
  · apply continuous_pi
    intro i
    by_cases h : N ≤ i
    · simpa only [tailExtend, dite_eq_left h] using
        (continuous_apply (⟨i, h⟩ : Ici N) : Continuous (fun x : TailBits (Ici N) => x ⟨i, h⟩))
    · simp only [tailExtend, dite_eq_right h]
      exact continuous_const
  · let r : Cantor → TailBits (Ici N) := fun x i => x i
    have cr : Continuous r := continuous_pi fun i => continuous_apply i.val
    intro U ou
    have eq : tailExtend N '' U =
        (r ⁻¹' U) ∩ PiNat.cylinder (fun _ => false) N := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have rt : r (tailExtend N x) = x := funext fun i => dite_eq_left i.property
        exact ⟨show r (tailExtend N x) ∈ U from rt.symm ▸ hx,
          PiNat.mem_cylinder_iff.mpr fun _ hi => dite_eq_right hi.not_ge⟩
      · rintro ⟨hy, cyl⟩
        refine ⟨r y, hy, funext fun i => ?_⟩
        by_cases h : N ≤ i
        · exact dite_eq_left h
        · exact (dite_eq_right h).trans (PiNat.mem_cylinder_iff.mp cyl i (lt_of_not_ge h)).symm
    rw [eq]
    exact (ou.preimage cr).inter (PiNat.isOpen_cylinder _ _ _)

private theorem tail_diff_subset {N : ℕ} (x y : TailBits (Ici N)) :
    {i | tailExtend N x i ≠ tailExtend N y i} ⊆ tailDiff (Ici N) x y := by
  intro i hi
  by_cases h : N ≤ i
  · exact ⟨h, fun eq => hi (by simp only [tailExtend, dite_eq_left h, eq])⟩
  · exact (hi (by simp only [tailExtend, dite_eq_right h])).elim

variable [CompleteSpace G] [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]

/-- Interpolating the first n coordinates gives a topologically convergent
sequence. The tail test controls its transporter Cauchy estimates. -/
private theorem transport_exhausted
    (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    {ψ : Cantor → X} (cont : Continuous ψ) {N : ℕ}
    (bound : ∀ n ∈ Ici N, (transportMass ri ψ).mass {n} ≤ 1)
    (x y : TailBits (Ici N)) (ex : (transportMass ri ψ).Exh (tailDiff (Ici N) x y)) :
    orbitRel G (ψ (tailExtend N x)) (ψ (tailExtend N y)) := by
  let a := tailExtend N x
  let b := tailExtend N y
  let z : ℕ → Cantor := fun n i => if i < n then b i else a i
  have lim : Tendsto z atTop (𝓝 b) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (ite_eq_left hn).symm
  have diff (n m : ℕ) : {i | z n i ≠ z m i} ⊆
      tailDiff (Ici N) x y ∩ (Iio (max n m) ∩ Ici (min n m)) := by
    intro i ne
    have ab : a i ≠ b i := fun eq => ne (by simp only [z, eq, ite_self])
    refine ⟨tail_diff_subset x y ab, ?_, ?_⟩
    · by_contra h
      have le : max n m ≤ i := le_of_not_gt h
      exact ne ((ite_eq_right ((le_max_left _ _).trans le).not_gt).trans
        (ite_eq_right ((le_max_right _ _).trans le).not_gt).symm)
    · by_contra h
      have lt : i < min n m := lt_of_not_ge h
      exact ne ((ite_eq_left (lt_min_iff.mp lt).1).trans (ite_eq_left (lt_min_iff.mp lt).2).symm)
  have fin (n m : ℕ) : {i | z n i ≠ z m i}.Finite :=
    (finite_Iio (max n m)).subset fun _ h => (diff n m h).2.1
  have cau (r : ℝ) (hr : 0 < r) : ∃ k, ∀ n ≥ k, ∀ m ≥ k,
      transportDist G (ψ (z n)) (ψ (z m)) < ENNReal.ofReal r := by
    obtain ⟨k, hk⟩ := ex r hr
    refine ⟨k, fun n hn m hm => lt_of_le_of_lt ?_ hk⟩
    apply change_le (fin n m)
    intro i hi
    exact ⟨(diff n m hi).1, (le_min hn hm).trans (diff n m hi).2.2⟩
  obtain ⟨n, close⟩ := transport_limit ri ((cont.tendsto b).comp lim) cau 1 zero_lt_one
  have last : orbitRel G (ψ (z n)) (ψ b) :=
    (transport_finite _ _).mp ((close n le_rfl).trans_le le_top)
  have sub : {i | z 0 i ≠ z n i} ⊆ Ici N := fun _ hi => (diff 0 n hi).1.choose
  have first : orbitRel G (ψ (z 0)) (ψ (z n)) :=
    (transport_finite _ _).mp ((change_le (fin 0 n) Subset.rfl).trans_lt
      (finite_cost (transportMass ri ψ) bound (fin 0 n) sub))
  have eq : z 0 = a := funext fun _ => ite_eq_right (Nat.not_lt_zero _)
  rw [eq] at first
  exact (orbitRel G).trans first last

local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group

/-- Uniformly vanishing one-bit costs force a nonmeagre orbit fiber
for any continuous reading into a classifiable action. -/
theorem tail_obstruction [MeasurableSpace X] [BorelSpace X]
    (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (hclass : OrbitCompact.Classifiable (orbitRel G (X := X)))
    {ψ : Cantor → X} (cont : Continuous ψ)
    (small : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ b,
      transportDist G (ψ b) (ψ (JPCube.flip {n} b)) < ε) :
    ∃ b, ¬ IsMeagre {c | orbitRel G (ψ b) (ψ c)} := by
  let P := transportMass ri ψ
  have sm (ε : ℝ≥0∞) (h : 0 < ε) : ∀ᶠ n in atTop, P.mass {n} ≤ ε :=
    (small ε h).mono fun _ hn => singleton_bound hn
  obtain ⟨N, bound⟩ := eventually_atTop.mp (sm 1 zero_lt_one)
  obtain ⟨ct, op⟩ := tailExtend_maps N
  obtain ⟨arity, f, mf, red⟩ := hclass
  let : PolishSpace (OrbitCompact.RelModel arity) := relModel_polish arity
  let F := f ∘ ψ ∘ tailExtend N
  have meas : Measurable F := mf.comp (cont.comp ct).measurable
  have compare (x y : TailBits (Ici N)) :
      orbitRel G (ψ (tailExtend N x)) (ψ (tailExtend N y)) ↔
      sourceOrbit (Equiv.Perm ℕ) (F x) (F y) :=
    (red _ _).trans (relIso_eq_actual_orbit arity _ _)
  have preserve (g : TailGroup (regularize P)) (x : TailBits (Ici N)) :
      sourceOrbit (Equiv.Perm ℕ) (F x) (F (g • x)) := by
    apply (compare _ _).mp
    apply transport_exhausted ri cont bound
    exact (regularize_preserves_exh P _).mp ((tailDiff_orbit _ _ _ _).mpr ⟨g, rfl⟩)
  obtain ⟨x, hx⟩ := nonmeagre_tail_permutation_orbit_fiber
    (regularized_small P sm (Ici N)) F meas preserve
  exact ⟨tailExtend N x, fun h =>
    hx ((h.preimage_of_isOpenMap ct op).mono fun y hy => (compare x y).mpr hy)⟩

end InvariantsUniversality.ProductsAndOrbit931
