import Faces
import TestDefs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Fin

/-! The simultaneous face decoder. Products are in the listed order, even
when the host is noncommutative. Incompatible codes give the zero real. -/
noncomputable section
namespace IU179
universe u
open Cardinal Topology Filter Multiplicative
open scoped Classical
variable {κ θ : Cardinal.{u}}

namespace Tests
variable {H : Type u} [Group H] [TopologicalSpace H] (B : Tests H κ)

abbrev Label := Σ j, ℕ → B.targets j

theorem labelCard (hκ : ℵ₀ ≤ κ) (hω : κ ^ ℵ₀ = κ) : #B.Label ≤ κ := by
  rw [Label, mk_sigma]
  refine (sum_le_sum _ (fun _ => κ) ?_).trans ?_
  · intro j
    rw [mk_arrow, lift_uzero, mk_nat, lift_aleph0]
    exact (power_le_power_right (B.targetCard j)).trans_eq hω
  · rw [sum_const, lift_id, lift_id]
    exact (mul_le_mul' B.keyCard le_rfl).trans_eq (mul_eq_self hκ)

def readBit {n : ℕ} (j : B.keys) (a : Fin n → ℕ → B.targets j) (k : ℕ) : Bool :=
  let _ := B.groups j
  decide ((List.ofFn fun i => a i k).prod ∈ B.sets j)

def decoder (e : B.Label ↪ κ.out) (n : ℕ) (c : Fin n → κ.out) (k : ℕ) : Bool :=
  decide (∃ (j : B.keys) (a : Fin n → ℕ → B.targets j),
    (∀ i, e ⟨j,a i⟩ = c i) ∧ B.readBit j a k = true)

theorem decode (e : B.Label ↪ κ.out) {n : ℕ} (hn : 0 < n) (j : B.keys)
    (a : Fin n → ℕ → B.targets j) :
    B.decoder e n (fun i => e ⟨j,a i⟩) = B.readBit j a := by
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [decoder, decide_eq_true_eq]
  constructor
  · rintro ⟨l,b,h,hb⟩
    have he := (Sigma.mk.inj (e.injective (h ⟨0,hn⟩))).1
    subst l
    have he' : b = a := funext fun i => eq_of_heq (Sigma.mk.inj (e.injective (h i))).2
    exact he' ▸ hb
  · exact fun h => ⟨j,a,fun _ => rfl,h⟩

end Tests

variable {I : Type u} {H : I → Type u} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]

/-- The same array will be used for every prime and every real p. -/
def Blocked (B : ∀ i, Tests (H i) κ) (T : Tables.{u}) : Prop :=
  ∀ (m : ℕ) (i : I) (j : (B i).keys)
    (L : ∀ t, Face (T.X m) t → ℕ → (B i).targets j),
    ¬ ∀ x : T.Tuple m, (B i).readBit j (fun t => L t (erase x t)) = T.bit m x

theorem blockedTables (hκ : ℵ₀ ≤ κ) (hω : κ ^ ℵ₀ = κ)
    (missing : MissingFaces κ θ) (hI : #I < 2 ^ κ) (B : ∀ i, Tests (H i) κ) :
    ∃ T : Tables.{u}, (∀ m i, #(T.X m i) ≤ θ) ∧ Nonempty T.Coord ∧ Blocked B T := by
  let e := fun i => (injectInto ((B i).labelCard hκ hω)).some
  choose X size omitA using fun m : ℕ => missing (m+2) (by omega)
  choose A miss using fun m : ℕ => omitA m I hI (fun i => (B i).decoder (e i) (m+2))
  have hu : #(ULift.{u} Unit) < 2 ^ κ := by
    rw [mk_uLift, mk_unit, lift_one]
    exact (one_le_aleph0.trans hκ).trans_lt (cantor κ)
  obtain ⟨_, hmiss⟩ := omitA 0 _ hu (fun _ _ _ => false)
  have ht : Nonempty (∀ i, X 0 i) := by
    by_contra! hempty
    have hu' : #(ULift.{u} Unit) ≤ κ := by
      rw [mk_uLift, mk_unit, lift_one]
      exact one_le_aleph0.trans hκ
    let a := (injectInto hu').some
    exact hmiss ⟨()⟩ (fun _ _ => a ⟨()⟩) (fun x => isEmptyElim x)
  refine ⟨⟨X,A⟩, size, ⟨⟨(0,0),0,erase ht.some 0⟩⟩, ?_⟩
  intro m i j L hall
  apply miss m i (fun t y => e i ⟨j,L t y⟩)
  intro x
  exact ((B i).decode (e i) (by omega) j (fun t => L t (erase x t))).trans (hall x)

/-- No hypothesis about closedness of the image. -/
def Omits (H E : Type u) [Group H] [TopologicalSpace H] [AddGroup E]
    [TopologicalSpace E] : Prop :=
  ¬ ∃ f : Multiplicative E →* H, IsEmbedding f

variable {E : Type u} [NormedAddCommGroup E]

def Records (T : Tables.{u}) (p : ℝ) (v : T.Coord → E) : Prop :=
  ∀ (m k : ℕ) (x : T.Tuple m),
    (T.bit m x k = true → ‖∑ i, v (T.point m k x i)‖ ≤
      ((↑(m+2 : ℕ) : ℝ) ^ (1/p - 1/2))) ∧
    (T.bit m x k = false → 1 ≤ ‖∑ i, v (T.point m k x i)‖)

theorem smallRow {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) :
    ∃ m : ℕ, ((↑(m+2 : ℕ) : ℝ) ^ (1/p - 1/2)) < ε := by
  have hn : 0 < -(1 / p - 1 / 2) :=
    neg_pos.mpr (sub_neg.mpr (one_div_lt_one_div_of_lt (by norm_num) hp))
  have h := (tendsto_rpow_neg_atTop hn).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  rw [neg_neg] at h
  exact (h.eventually (gt_mem_nhds hε)).exists

theorem blocksEmbedding {T : Tables.{u}} {B : ∀ i, Tests (H i) κ} (hb : Blocked B T)
    {p : ℝ} (hp : 2 < p) {v : T.Coord → E} (hv : Records T p v) (i : I) :
    Omits (H i) E := by
  rintro ⟨f,hf⟩
  let g : E → H i := fun x => f (ofAdd x)
  have hg : IsEmbedding g := hf
  have hball := Metric.ball_mem_nhds (0 : E) (zero_lt_one : (0 : ℝ) < 1)
  rw [hg.isInducing.nhds_eq_comap, mem_comap] at hball
  obtain ⟨U,hU,hsub⟩ := hball
  have hg0 : g 0 = 1 := map_one f
  rw [hg0] at hU
  obtain ⟨j,hj,hj'⟩ := (B i).base U hU
  let _ := (B i).groups j
  let F := ((B i).homs j).comp f
  have hsmall : g ⁻¹' ((B i).homs j ⁻¹' (B i).sets j) ∈ 𝓝 (0 : E) :=
    hg.continuous.continuousAt.preimage_mem_nhds (hg0.symm ▸ hj)
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hsmall
  obtain ⟨m,hm⟩ := smallRow hp hε
  apply hb m i j (fun t y k => F (ofAdd (v (T.tag m k t y))))
  intro x
  funext k
  let r := fun t => v (T.point m k x t)
  have hprod : (List.ofFn fun t => F (ofAdd (r t))).prod = F (ofAdd (∑ t, r t)) := by
    rw [ofAdd_sum, ← Fin.prod_ofFn, map_list_prod, List.map_ofFn]
    rfl
  apply Bool.eq_iff_iff.mpr
  rw [Tests.readBit, decide_eq_true_eq]
  change (List.ofFn fun t => F (ofAdd (r t))).prod ∈ (B i).sets j ↔ _
  rw [hprod]
  constructor
  · intro h
    have hlt : ∑ t, r t ∈ Metric.ball (0 : E) 1 := hsub (hj' h)
    rw [Metric.mem_ball, dist_zero_right] at hlt
    exact Bool.eq_true_of_not_eq_false fun hfalse => hlt.not_ge ((hv m k x).2 hfalse)
  · intro h
    apply hε' (a := ∑ t, r t)
    rw [Metric.mem_ball, dist_zero_right]
    exact ((hv m k x).1 h).trans_lt hm

end IU179

#print axioms IU179.blockedTables
#print axioms IU179.blocksEmbedding
