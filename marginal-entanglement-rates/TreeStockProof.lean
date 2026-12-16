module

public import Mathlib.Data.Fin.Embedding
public import RatePartition
public import SeedUniform
public import BellSide
public import RateBank
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import RateGrid
public import RateTensor
public import RateIdeal

@[expose] public section

set_option synthInstance.maxSize 1024
/-! Reserve one bounded window of edge pairs for each communicated qubit.
Within such a window use the path between the requested endpoints.
All directed edges have their own independently prepared stock. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {L A : Type} [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Zero (D i)]
  {π : L → L} {v : Product D → ℂ} {w : ∀ c, Local π D c → ℂ}

abbrev Link (v : Product D → ℂ) := {e : L × L // Edge v e.1 e.2}

instance linkFin (v : Product D → ℂ) : Fintype (Link v) := by
  classical
  unfold Link
  exact Subtype.fintype _

inductive Path (E : L → L → Prop) : L → L → ℕ → Prop where
  | here (i : L) : Path E i i 0
  | step {i j k : L} {n : ℕ} : Path E i j n → E j k → Path E i k (n+1)

def Connects (π : L → L) (v : Product D → ℂ) (b : ℕ) :=
  ∀ i j, π i = π j → ∃ n ≤ b, Path (Edge v) i j n

theorem routing_cost (h : ∀ i j, π i=π j ↔ Relation.ReflTransGen (Edge v) i j) :
    ∃ b : ℕ, 0 < b ∧ Connects π v b := by
  let T := {e : L×L // π e.1 = π e.2}
  have hh (a : T) : ∃ n, Path (Edge v) a.val.1 a.val.2 n := by
    have ht := (h _ _).mp a.property
    generalize a.val.1 = i, a.val.2 = j at ht ⊢
    induction ht with
    | refl => exact ⟨0,.here _⟩
    | tail _ e ih =>
      obtain ⟨n,p⟩ := ih
      exact ⟨_,.step p e⟩
  choose n p using hh
  obtain ⟨b,_,hb,_,h'⟩ := common_constants n (fun _ => 1) (fun _ => by norm_num)
  refine ⟨b,hb,?_⟩
  intro i j hij
  let a : T := ⟨(i,j),hij⟩
  exact ⟨n a,(h' a).1,p a⟩

theorem filter_stock (v : Product D → ℂ) :
    ∃ R : ℕ, ∃ δ : ℝ, 0 < R ∧ 0 < δ ∧
    ∃ M : Link v → Try D, ∀ a, Reliable v a.val.1 a.val.2 R δ (M a) := by
  choose M r ε hp he using (fun a : Link v => reliable_on_edge a.property)
  obtain ⟨R,δ,hR,hδ,hs⟩ := common_constants r ε hp
  exact ⟨R,δ,hR,hδ,M,fun a => he a R (hs a).1 δ (hs a).2⟩

open Marginal.Hash

def repeatTele {X : Type} [Fintype X] [DecidableEq X] (n : ℕ)
    (ρ : Op (Word Unit × X)) := (tele (X:=X) (0:Word Unit) 0)^[n] ρ

lemma routed_bit {X : Type} [Fintype X] [DecidableEq X] {i j : L} {n : ℕ}
    (p : Path (Edge v) i j n) (ρ : Op (Word Unit × X)) :
    repeatTele n ρ = ρ := by
  induction p with
  | here => rfl
  | step _ _ ih =>
    rw [repeatTele,Function.iterate_succ_apply',exact_clean]
    exact ih

/-- The slot offset depends only on the path step, not the selected
edge; distinct steps or distinct calls never consume the same Bell pair. -/
def port {b s q : ℕ} (h : s*b ≤ q) (u : Fin s × Fin b) : Fin q :=
  Fin.castLE h (finProdFinEquiv u)

lemma port_injective {b s q : ℕ} (h : s*b ≤ q) : Function.Injective (port h) := by
  intro a x he
  apply finProdFinEquiv.injective
  exact Fin.ext (congrArg (fun t : Fin q => t.val) he)





end Marginal.Seed
end

/-! Any finite Kraus implementation of the response, including a
protocol with arbitrary ancillary registers, has the test-pullback
property. This separate lemma avoids any quantification over norms. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {X Y Z A : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype A]

def action (K : A → Matrix Y X ℂ) (ρ : Op X) := ∑ i, substate (K i) ρ
def response (K : A → Matrix Y X ℂ) (E : Op Y) := ∑ i, (K i)ᴴ * E * K i

theorem adjoint_response (K : A → Matrix Y X ℂ) (ρ : Op X) (E : Op Y) :
    prob (action K ρ) E = prob ρ (response K E) := by
  simp only [action,response,prob,Finset.sum_mul,Finset.mul_sum,trace_sum,Complex.re_sum]
  exact sum_congr rfl fun i _ => mass_relation (K i) ρ E

theorem response_nonneg (K : A → Matrix Y X ℂ) {E : Op Y} (h : 0 ≤ E) :
    0 ≤ response K E :=
  sum_nonneg fun i _ => (h.posSemidef.conjTranspose_mul_mul_same _).nonneg

theorem process_kraus (K : A → Matrix Y X ℂ) (ht : ∑ i, (K i)ᴴ*K i = 1) :
    Process (action K) := by
  have h : response K 1 = 1 := by simp only [response,Matrix.mul_one,ht]
  constructor
  · intro ρ hs
    refine ⟨sum_nonneg fun i _ => substate_nonneg hs _,?_⟩
    rw [adjoint_response,h]; exact hs.2
  intro E hp hb
  refine ⟨response K E,response_nonneg _ hp,?_,fun σ _ => adjoint_response _ _ _⟩
  have he := response_nonneg K (sub_nonneg.mpr hb)
  simp only [response,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib,Matrix.mul_one,ht] at he
  exact sub_nonneg.mp he

theorem process_comp {F : Op X → Op Y} {G : Op Y → Op Z}
    (hF : Process F) (hG : Process G) : Process (G ∘ F) := by
  refine ⟨fun ρ h => hG.1 _ (hF.1 _ h),?_⟩
  intro E hp hb
  obtain ⟨A,ha,ha',he⟩ := hG.2 E hp hb
  obtain ⟨B,hh,hh',hf⟩ := hF.2 A ha ha'
  exact ⟨B,hh,hh',fun σ h => (he _ (hF.1 σ h)).trans (hf _ h)⟩



end Marginal.Seed
end

/-! A fixed expansion chosen before the bulk witness. One auxiliary
block costs C inputs per site, independently of its length. -/
namespace Marginal.Seed
theorem expansion (r η : ℝ) (hη : 0<η) (C : ℕ) :
    ∃ a : ℕ, 0<a ∧ ∀ n m k : ℕ, 0<n → 0<m → 0<k →
    (r-η/2)*n < m → (r-η)*(a*k*n + C*m*k:ℕ) < (a*k*m:ℕ) := by
  obtain ⟨a,ha⟩ := exists_nat_gt ((C:ℝ) * r^2 / (η/2))
  have ha' : 0<a := by exact_mod_cast (show (0:ℝ)<a from lt_of_le_of_lt (by positivity) ha)
  refine ⟨a,ha',?_⟩
  intro n m k hn hm hk hm'
  push_cast
  by_cases h : r ≤ η
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (by positivity)) (by positivity)
  have hh : 0 < r-η := sub_pos.mpr (not_le.mp h)
  have hg : 0 < r-η/2 := by linarith
  have hl : (r-η)*a < (r-η/2)*(a-C*(r-η)) := by
    have he : (r-η/2)*(r-η) ≤ r^2 := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) hh.le (by linarith)
    have ht := (div_lt_iff₀ (by positivity : 0<η/2)).mp ha
    nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) C)]
  have hc : 0 < (a:ℝ)-C*(r-η) :=
    pos_of_mul_pos_right (lt_trans (by positivity) hl) hg.le
  have hv := (mul_lt_mul_of_pos_right hl (show (0:ℝ)<n by positivity)).trans_eq
    (show (r-η/2)*(a-C*(r-η))*n = (r-η/2)*n*(a-C*(r-η)) by ring)
  have hx := mul_lt_mul_of_pos_right
    (hv.trans (mul_lt_mul_of_pos_right hm' hc)) (show (0:ℝ)<k by positivity)
  linarith

theorem supply_cost (e b R n₀ m k : ℕ) :
    e * (96*(b*m*k)) * R * n₀ = (e * 96 * b * R * n₀) * m * k := by ring


end Marginal.Seed

/-! A source is used by its attainable finite blocks. A marginal block
can have arbitrary correlations; independent calls tensor the *blocks*.
We work at every finite candidate rate, so infinite suprema cause no
exception for product targets. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  {v : X → ℂ}

abbrev Source (X : Type) :=
  ∀ (A : Type) [Fintype A] [DecidableEq A], ℕ → Op (A → X) → Prop

structure Run (S : Source X) where
  A : Type
  [fin : Fintype A]
  [dec : DecidableEq A]
  [inh : Nonempty A]
  n : ℕ
  positive : 0<n
  ρ : Op (A → X)
  state : State ρ
  available : S A n ρ

attribute [instance] Run.fin Run.dec Run.inh

variable {S : Source X} {r : ℝ}

def AtRate (S : Source X) (r : ℝ) (good : Run S → ℝ → Prop) :=
  ∀ ε : ℝ, 0<ε → ∀ η : ℝ, 0<η → ∃ z : Run S,
    (r-η)*z.n < Fintype.card z.A ∧ good z ε

def defectRate (S : Source X) (v : X → ℂ) (r : ℝ) :=
  AtRate S r (fun z ε => defects v z.ρ ≤ ε*Fintype.card z.A)

def averageRate (S : Source X) (v : X → ℂ) (r : ℝ) :=
  AtRate S r (fun z ε => ∃ e : z.A → ℝ, (∑ i, e i) ≤ ε*Fintype.card z.A ∧
    ∀ i, close (marginal (D:=fun _ => X) i z.ρ) (pure v) (e i))

def marginalRate (S : Source X) (v : X → ℂ) (r : ℝ) :=
  AtRate S r (fun z ε => ∀ i, close (marginal (D:=fun _ => X) i z.ρ) (pure v) ε)

def jointRate (S : Source X) (v : X → ℂ) (r : ℝ) :=
  AtRate S r (fun z ε => close z.ρ (pure (repeated z.A v)) ε)

theorem average_defect (hv : UnitVec v) (h : averageRate S v r) : defectRate S v r := by
  intro ε he η ht
  obtain ⟨z,hz,e,he',hz'⟩ := h ε he η ht
  refine ⟨z,hz,le_trans ?_ he'⟩
  apply sum_le_sum
  intro i _
  rw [site,marginal_prob]
  exact infidelity_of_close hv (hz' i)

theorem marginal_average (h : marginalRate S v r) : averageRate S v r := by
  intro ε he η ht
  obtain ⟨z,hz,hz'⟩ := h ε he η ht
  exact ⟨z,hz,fun _ => ε,by simp [mul_comm],hz'⟩

lemma copy_defects (v : X → ℂ) (U : Type) [Fintype U] [DecidableEq U]
    {ρ : Op (A → X)} (hs : State ρ) :
    defects v (copiesOf U ρ) = Fintype.card U * defects v ρ := by
  rw [defects,Fintype.sum_prod_type]
  simp only [site,fun u i => copies_test hs u i (pure v),sum_const,card_univ,nsmul_eq_mul]
  rfl

lemma output_defect (hv : UnitVec v) {ρ : Op (A → X)} (hs : State ρ) (i : A) :
    1 - prob (marginal (D:=fun _ => X) i ρ) (pure v) ≤ loss v ρ := by
  rw [loss,← tensor_copy_pure,← marginal_prob]
  exact sub_le_sub_left
    (prob_mono hs.1 (tensor_dom (D:=fun _ => X) (fun _ => pure v) (fun _ => project_pure hv) i)) _

theorem joint_marginal (hv : UnitVec v) (h : jointRate S v r) : marginalRate S v r := by
  intro ε he η ht
  let t : ℝ := min 1 (ε/2)
  have hp : 0<t := lt_min (by norm_num) (by positivity)
  obtain ⟨z,hz,hz'⟩ := h (t^2) (by positivity) η ht
  refine ⟨z,hz,?_⟩
  intro i
  have he' := infidelity_of_close (unit_repeated z.A hv) hz'
  exact close_weaken (close_of_infidelity hv (marginal_state i z.state) hp (min_le_left ..)
    ((output_defect hv z.state i).trans he')) (by have := min_le_right (1:ℝ) (ε/2);unfold t;linarith)

theorem seed_exists (hv : UnitVec v) (h : defectRate S v r)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ z : Run S, ∃ i : z.A, close (marginal (D:=fun _ => X) i z.ρ) (pure v) δ := by
  let t : ℝ := min 1 (δ/2)
  have hp : 0<t := lt_min (by norm_num) (by positivity)
  obtain ⟨z,_,he⟩ := h (t^2) (by positivity) 1 (by norm_num)
  have h' : ∃ i : z.A, 1 - prob z.ρ (site i (pure v)) ≤ t^2 := by
    by_contra! e
    have hl := Finset.sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => e i)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at hl
    exact (not_lt_of_ge he) hl
  obtain ⟨i,hi⟩ := h'
  rw [site,marginal_prob] at hi
  exact ⟨z,i,close_weaken (close_of_infidelity hv (marginal_state i z.state) hp (min_le_left ..)
    hi) (by have := min_le_right (1:ℝ) (δ/2);unfold t;linarith)⟩




end Marginal.Seed
end

/-! A fixed seed call per filter attempt, chosen before the target accuracy
for the eventual joint product. A bank has one block on every edge, not
one block per component. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {L A : Type} [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Zero (D i)]
  {π : L → L} {v : Product D → ℂ} {w : ∀ c, Local π D c → ℂ}

open Marginal.Hash
variable {S : Source (Product D)} {r : ℝ}

structure Plant (S : Source (Product D)) (v : Product D → ℂ) where
  seed : Run S
  i : seed.A
  R : ℕ
  positive : 0 < R
  M : Link v → Try D
  noisy : ∀ a : Link v,
    let ρ := restart (substate (kernel (M a) a.val.1 a.val.2)
      (marginal (D:=fun _ => Product D) i seed.ρ)) R
    State ρ ∧ 999/1000 ≤ prob ρ Bell

lemma make_plant (hv : UnitVec v) (h : defectRate S v r) : Nonempty (Plant S v) := by
  obtain ⟨R,δ,hR,hδ,M,hM⟩ := filter_stock v
  obtain ⟨z,i,hi⟩ := seed_exists hv h δ hδ
  exact ⟨⟨z,i,R,hR,M,fun a => hM a _ (marginal_state i z.state) hi⟩⟩

abbrev Stock (v : Product D → ℂ) (k : ℕ) := Link v → Pair (Fin (32*k))

def Plant.pre (B : Plant S v) (a : Link v) : Op Two :=
  restart (substate (kernel (B.M a) a.val.1 a.val.2)
    (marginal (D:=fun _ => Product D) B.i B.seed.ρ)) B.R

def Plant.spend (B : Plant S v) (k : ℕ) := Fintype.card (Link v) * (96*k) * B.R * B.seed.n

def Plant.supply (B : Plant S v) {k : ℕ} (C : Code (Fin (32*k))) : Op (Stock v k) :=
  tensor (D:=fun _ : Link v => Pair (Fin (32*k))) (fun a => distill C (B.pre a))

def clean (v : Product D → ℂ) (k : ℕ) : Op (Stock v k) :=
  tensor (D:=fun _ : Link v => Pair (Fin (32*k))) (fun _ => density 0 0)

lemma clean_state (v : Product D → ℂ) (k : ℕ) : State (clean v k) :=
  tensor_state _ (fun _ => density_state _ _)

lemma edge_quality (B : Plant S v) {k : ℕ} {C : Code (Fin (32*k))}
    (hc : Works C k) (a : Link v) :
    State (distill C (B.pre a)) ∧ close (distill C (B.pre a)) (density 0 0) ((3/4:ℝ)^k) :=
  distill_correct hc (Fintype.card_fin _) (B.noisy a).1 (B.noisy a).2

lemma supply_quality (B : Plant S v) {k : ℕ} {C : Code (Fin (32*k))}
    (hc : Works C k) {t : ℝ} (ht : 0<t) (ht1 : t ≤ 1)
    (he : Fintype.card (Link v) * (3/4:ℝ)^k ≤ t^2) :
    State (B.supply C) ∧ close (B.supply C) (clean v k) (2*t) := by
  refine ⟨tensor_state _ (fun a => (edge_quality B hc a).1),?_⟩
  obtain ⟨u,hu,h⟩ := word_pure (Fin (32*k))
  rw [clean,h]
  exact bank_close hu _ (fun a => (edge_quality B hc a).1)
    (fun a => h ▸ (edge_quality B hc a).2) ht ht1 he

lemma bank_threshold (v : Product D → ℂ) {t : ℝ} (ht : 0<t) :
    ∃ k : ℕ, 0<k ∧ ∀ j ≥ k, Fintype.card (Link v) * (3/4:ℝ)^j ≤ t^2 := by
  obtain ⟨n,h⟩ := exists_pow_lt_of_lt_one
    (show 0<t^2 / ((Fintype.card (Link v):ℝ)+1) by positivity) (show (3/4:ℝ)<1 by norm_num)
  refine ⟨n+1,by omega,?_⟩
  intro j hj
  have hz := (pow_le_pow_of_le_one (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)
    (show n ≤ j by omega)).trans h.le
  have he := (le_div_iff₀ (by positivity)).mp hz
  nlinarith [pow_nonneg (by norm_num : 0 ≤ (3/4:ℝ)) j]




end Marginal.Seed
end

/-! A finite instruction list. No target fidelity, error threshold, rate
hypothesis or asymptotic assertion is part of this definition. All
Bell resources are manufactured from charged calls to the same source. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {L A : Type} [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Zero (D i)]
  {π : L → L} {v : Product D → ℂ} {w : ∀ c, Local π D c → ℂ}

open Marginal.Hash
variable {S : Source (Product D)}

structure Recipe (S : Source (Product D)) (v : Product D → ℂ) where
  bulk : Run S
  repeats : ℕ
  positive : 0 < repeats
  π : L → L
  w : ∀ c, Local π D c → ℂ
  unit : ∀ c, UnitVec (w c)
  factors : splits π v w
  P : Patch π D w (Fin repeats × bulk.A)
  B : Plant S v
  k : ℕ
  bankSize : 0 < k
  C : Code (Fin (32*k))
  syndromes : Works C k
  b : ℕ
  routing : Connects π v b
  enough : (2 * uses P) * b ≤ 32*k

namespace Recipe
variable (T : Recipe S v)
abbrev Sites := Fin T.repeats × T.bulk.A
abbrev Resources := Stock v T.k
def cost := T.repeats*T.bulk.n + T.B.spend T.k
def ideal : Op (T.Sites → Product D) :=
  runPatch T.P (copiesOf (Fin T.repeats) T.bulk.ρ)
def input : Op T.Resources := T.B.supply T.C
def perfect : Op T.Resources := clean v T.k

lemma cost_pos : 0 < T.cost := Nat.add_pos_left (Nat.mul_pos T.positive T.bulk.positive) _
lemma card_sites : Fintype.card T.Sites = T.repeats * Fintype.card T.bulk.A := by
  unfold Sites;rw [Fintype.card_prod,Fintype.card_fin]

lemma ideal_state : State T.ideal :=
  patch_state T.P (copies_state _ T.bulk.state)

lemma input_state : State T.input :=
  tensor_state _ (fun a => (edge_quality T.B T.syndromes a).1)

lemma perfect_state : State T.perfect := clean_state _ _

/-- Port allocation unique across all calls and all path steps.
Duplicating the schedule on all edges suffices even for adaptive calls. -/
theorem disjoint_ports :
    Function.Injective (port T.enough) := port_injective _

theorem communication {i j : L} (h : T.π i = T.π j) :
    ∃ n ≤ T.b, Path (Edge v) i j n ∧
      ∀ (X : Type) [Fintype X] [DecidableEq X] (ρ : Op (Word Unit × X)), repeatTele n ρ = ρ := by
  obtain ⟨n,hn,hp⟩ := T.routing i j h
  exact ⟨n,hn,hp,fun X _ _ ρ => routed_bit hp ρ⟩

abbrev Response := Op T.Resources → Op (T.Sites → Product D)

/-- This property quantifies only over a fixed circuit's handling
of its auxiliary resource input. On the perfect bank it performs
the intended circuit; on the actual noisy bank it is a physical
response. No bound on the latter output is assumed. -/
def Executes (F : T.Response) : Prop := Process F ∧ F T.perfect = T.ideal

def Robust (ε : ℝ) : Prop := ∀ F : T.Response, T.Executes F →
    State (F T.input) ∧ close (F T.input) (pure (repeated T.Sites v)) ε

theorem robust (hv : UnitVec v) {t : ℝ} (ht : 0<t) (ht1 : t ≤ 1)
    (he : Fintype.card (Link v) * (3/4:ℝ)^T.k ≤ t^2)
    (h : loss v T.ideal ≤ t^2) {ε : ℝ} (hz : 4*t ≤ ε) : T.Robust ε := by
  intro F hf
  have hB := (supply_quality T.B T.syndromes ht ht1 he).2
  have hs := hf.1.contract T.input_state T.perfect_state hB
  rw [hf.2] at hs
  exact ⟨hf.1.1 _ T.input_state,close_weaken
    (close_add hs (close_of_infidelity (unit_repeated T.Sites hv) T.ideal_state ht ht1 h))
    (by linarith)⟩

def Safe (ε : ℝ) :=
  ∃ t : ℝ, 0<t ∧ t ≤ 1 ∧ Fintype.card (Link v) * (3/4:ℝ)^T.k ≤ t^2 ∧
    loss v T.ideal ≤ t^2 ∧ 4*t ≤ ε

lemma from_safe (hv : UnitVec v) {ε : ℝ} (h : T.Safe ε) : T.Robust ε := by
  obtain ⟨_,ht,ht1,he,hh,hz⟩ := h
  exact T.robust hv ht ht1 he hh hz

end Recipe


end Marginal.Seed
end

/-! Finite-block rate compiler. No assumption on how fast the marginal
error tends to zero. The small seed and the (much better) bulk run do
not have to be the same block. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {L A : Type} [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Zero (D i)]
  {π : L → L} {v : Product D → ℂ} {w : ∀ c, Local π D c → ℂ}

open Marginal.Hash
variable {S : Source (Product D)} {r : ℝ}

theorem scaled_budget {a m k u : ℕ} (ha : 0<a)
    (h : (u:ℝ) ≤ 1/(a:ℝ)*(((a*k)*m:ℕ):ℝ)) :
    u ≤ m*k := by
  have he : (a:ℝ) ≠ 0 := by positivity
  have h' : (u:ℝ) ≤ (m:ℝ)*k := by
    push_cast at h
    refine h.trans_eq ?_
    field_simp
  exact_mod_cast h'

theorem compile_linear (hv : UnitVec v) (h : defectRate S v r)
    (ε η : ℝ) (he : 0 < ε) (hη : 0 < η) :
    ∃ u k₀ : ℕ, 0<u ∧ 0<k₀ ∧ ∀ k ≥ k₀, ∃ T : Recipe S v,
      T.cost = u*k ∧ (r-η)*T.cost < Fintype.card T.Sites ∧ k ≤ T.cost ∧
      k ≤ Fintype.card T.Sites ∧ T.Safe ε := by
  let t : ℝ := min 1 (ε/4)
  have ht : 0<t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 := min_le_left ..
  have htε : 4*t ≤ ε := by have := min_le_right (1:ℝ) (ε/4);unfold t;linarith
  obtain ⟨π,hπ⟩ := component_labels v
  obtain ⟨w,hw,hs⟩ := split_projector hv hπ
  obtain ⟨b,hb,hr⟩ := routing_cost hπ
  obtain ⟨B⟩ := make_plant hv h
  let c := Fintype.card (Link v)*96*b*B.R*B.seed.n
  obtain ⟨a,ha,ha'⟩ := expansion r η hη c
  let μ := min (1/(a:ℝ)) (t^2)
  have hμ : 0 < μ := lt_min (by positivity) (by positivity)
  obtain ⟨δ,hd,hp⟩ := patch_exists (π:=π) (v:=v) (w:=w) hs hw μ hμ
  obtain ⟨z,hz,hz'⟩ := h δ hd (η/2) (by positivity)
  let m := Fintype.card z.A
  have hm : 0<m := Fintype.card_pos
  obtain ⟨k₀,hk₀,htail⟩ := bank_threshold v ht
  refine ⟨a*z.n+c*m,k₀,Nat.add_pos_left (Nat.mul_pos ha z.positive) _,hk₀,?_⟩
  intro k hk
  have hk' := hk₀.trans_le hk
  let K := b*m*k
  have hkK : k ≤ K := Nat.le_mul_of_pos_left _ (Nat.mul_pos hb hm)
  have hK := hk'.trans_le hkK
  obtain ⟨C,hC⟩ := code_exists hK (Fintype.card_fin (32*K))
  let q := a*k
  have hq : 0<q := Nat.mul_pos ha hk'
  letI : NeZero q := ⟨hq.ne'⟩
  obtain ⟨P,hu,hf⟩ := hp (Fin q × z.A)
  have hcard : Fintype.card (Fin q × z.A) = (a*k)*m := by rw [Fintype.card_prod,Fintype.card_fin]
  have hu' : uses P ≤ m*k := by
    rw [hcard] at hu
    exact scaled_budget ha (hu.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)))
  have hen : (2*uses P)*b ≤ 32*K := by
    calc
      _ ≤ (2*(m*k))*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu')
      _ = 2*K := by unfold K;ring
      _ ≤ _ := Nat.mul_le_mul_right K (by decide)
  let T : Recipe S v := ⟨z,q,hq,π,w,hw,hs,P,B,K,hK,C,hC,b,hr,hen⟩
  have hsite : Fintype.card T.Sites = a*k*m := hcard
  have hcost : T.cost = a*k*z.n + c*m*k := by
    change a*k*z.n + Fintype.card (Link v)*(96*(b*m*k))*B.R*B.seed.n = _
    rw [supply_cost]
  have hkq : k ≤ a*k := Nat.le_mul_of_pos_left _ ha
  refine ⟨T,?_,?_,?_,?_,t,ht,ht1,htail K (hk.trans hkK),?_,htε⟩
  · rw [hcost];ring
  · rw [hsite,hcost];exact ha' _ _ _ z.positive hm hk' hz
  · rw [hcost]
    exact (hkq.trans (Nat.le_mul_of_pos_right _ z.positive)).trans (Nat.le_add_right ..)
  · rw [hsite];exact hkq.trans (Nat.le_mul_of_pos_right _ hm)
  have hz'' : defects v (copiesOf (Fin q) z.ρ) ≤ δ * Fintype.card (Fin q × z.A) := by
    rw [copy_defects v _ z.state,Fintype.card_prod,Nat.cast_mul,mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left hz' (by positivity)
  exact (hf _ (copies_state _ z.state) hz'').trans (min_le_right ..)

theorem compile_at_scale (hv : UnitVec v) (h : defectRate S v r)
    (ε η : ℝ) (he : 0 < ε) (hη : 0 < η) :
    ∃ k₀ : ℕ, 0<k₀ ∧ ∀ k ≥ k₀, ∃ T : Recipe S v,
      (r-η)*T.cost < Fintype.card T.Sites ∧ k ≤ T.cost ∧
      k ≤ Fintype.card T.Sites ∧ T.Safe ε := by
  obtain ⟨u,k₀,_,hk,t⟩ := compile_linear hv h ε η he hη
  refine ⟨k₀,hk,?_⟩
  intro k hk'
  obtain ⟨T,_,hT⟩ := t k hk'
  exact ⟨T,hT⟩

end Marginal.Seed
end

/-! Product distribution of the independent Bell words. These are
unobserved mixture labels used in the proof, not classical outcomes
available to the laboratories. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [DecidableEq X]

def iid (p : J → I → ℝ) (a : J → I) := ∏ j, p j (a j)

lemma iid_nonneg {p : J → I → ℝ} (hp : ∀ j i, 0 ≤ p j i) (a : J → I) :
    0 ≤ iid p a := prod_nonneg fun j _ => hp _ _

lemma iid_total {p : J → I → ℝ} (hp : ∀ j, ∑ i, p j i = 1) :
    ∑ a, iid p a = 1 := by
  unfold iid
  rw [← Fintype.prod_sum (κ:=fun _ : J => I) p]
  exact prod_eq_one fun j _ => hp j

variable (good : I → Prop) [DecidablePred good]

lemma iid_one {p : J → I → ℝ} (hp : ∀ j, ∑ i, p j i = 1) (j : J) :
    (∑ a : J → I, if good (a j) then 0 else iid p a)
      = ∑ i, if good i then 0 else p j i := by
  let q (c : J) (i : I) := if c=j ∧ good i then 0 else p c i
  have hz (a : J → I) : (if good (a j) then 0 else iid p a) = ∏ c, q c (a c) := by
    by_cases h : good (a j)
    · rw [if_pos h];symm;apply prod_eq_zero (mem_univ j);simp [q,h]
    rw [if_neg h,iid]
    apply prod_congr rfl;intro c _
    by_cases hc : c=j
    · subst c;simp [q,h]
    simp [q,hc]
  simp_rw [hz]
  rw [← Fintype.prod_sum (κ:=fun _ : J => I) q,prod_eq_single j]
  · simp [q]
  · intro c _ hc;simp [q,hc,hp]
  simp

theorem iid_fail {p : J → I → ℝ} (hn : ∀ j i, 0 ≤ p j i) (hp : ∀ j, ∑ i, p j i = 1)
    {ε : ℝ} (he : ∀ j, (∑ i, if good i then 0 else p j i) ≤ ε) :
    (∑ a : J → I, if ∀ j, good (a j) then 0 else iid p a) ≤ Fintype.card J * ε := by
  calc
    _ ≤ ∑ a : J → I, ∑ j, if good (a j) then 0 else iid p a := by
      apply sum_le_sum
      intro a _
      have hz (j : J) : 0 ≤ if good (a j) then 0 else iid p a := by
        split;exact le_refl _;exact iid_nonneg hn a
      split
      · exact sum_nonneg fun j _ => hz j
      next h =>
        obtain ⟨j,hj⟩ := not_forall.mp h
        simpa only [if_neg hj] using (single_le_sum (fun i _ => hz i) (mem_univ j))
    _ ≤ ∑ _ : J, ε := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [iid_one good hp j];exact he j
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem iid_operator (p : J → I → ℝ) (F : J → I → Op X) :
    tensor (D:=fun _ : J => X) (fun j => ∑ i, p j i • F j i) =
    ∑ a : J → I, iid p a • tensor (D:=fun _ : J => X) (fun j => F j (a j)) := by
  ext x y
  simp only [tensor,of_apply,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib,iid,Complex.ofReal_prod]



end Marginal.Seed
end

/-! The decoded resource is exactly a classical mixture of Bell words.
Joint mass of all flawed branches is exponentially small, whether
or not the protocol can identify a bad branch. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {L A : Type} [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Zero (D i)]
  {π : L → L} {v : Product D → ℂ} {w : ∀ c, Local π D c → ℂ}

open Marginal.Hash
namespace Recipe
variable {S : Source (Product D)} (T : Recipe S v)

abbrev Bits := Fin (32*T.k)
abbrev Err := Raw T.Bits → Label
abbrev World := Link v → T.Err

def singleWeight (e : Link v) (a : T.Err) := Marginal.Hash.weight (law (T.B.pre e)) a

lemma singleWeight_nonneg (e : Link v) (a : T.Err) : 0 ≤ T.singleWeight e a :=
  by
    unfold singleWeight Marginal.Hash.weight
    apply prod_nonneg
    intro i _
    exact prob_nonneg (T.B.noisy e).1.1 (phi_psd (a i))

lemma singleWeight_total (e : Link v) : ∑ a, T.singleWeight e a = 1 :=
  Marginal.Hash.mass (Raw T.Bits) (p:=law (T.B.pre e)) (law_mass (T.B.noisy e).1)

lemma singleWeight_tail (e : Link v) :
    (∑ a : T.Err, if Marginal.Hash.count a ≤ T.k then 0 else T.singleWeight e a) ≤ (3/4:ℝ)^T.k := by
  have hi : Fintype.card (Raw T.Bits) = 96*T.k := by
    simp only [Raw,Aux,Fintype.card_sum,Bits,Fintype.card_fin];omega
  exact Marginal.Hash.tail _ hi (p:=law (T.B.pre e)) (fun i => prob_nonneg (T.B.noisy e).1.1 (phi_psd i))
    (law_mass (T.B.noisy e).1) (by rw [law,target_phi];exact (T.B.noisy e).2)

def weightOf (a : T.World) := iid T.singleWeight a
def healthy (a : T.World) := ∀ e, Marginal.Hash.count (a e) ≤ T.k
instance healthyDec : DecidablePred T.healthy := fun a => by unfold healthy;infer_instance

lemma weight_nonnegative (a : T.World) : 0 ≤ T.weightOf a :=
  iid_nonneg T.singleWeight_nonneg a

lemma total_weight : ∑ a, T.weightOf a = 1 := iid_total T.singleWeight_total

lemma failure_bound :
    (∑ a, if T.healthy a then 0 else T.weightOf a) ≤ Fintype.card (Link v) * (3/4:ℝ)^T.k :=
  iid_fail (fun a : T.Err => Marginal.Hash.count a ≤ T.k)
    T.singleWeight_nonneg T.singleWeight_total T.singleWeight_tail

def wordState (a : T.World) : Op T.Resources :=
  tensor (D:=fun _ : Link v => Pair T.Bits) (fun e => result T.C (a e))

lemma word_valid (a : T.World) : State (T.wordState a) :=
  tensor_state _ fun _ => density_state _ _

theorem unobserved_mixture :
    T.input = ∑ a, T.weightOf a • T.wordState a := by
  unfold input Plant.supply weightOf wordState
  rw [← iid_operator (X:=Pair T.Bits) T.singleWeight (fun _ a => result T.C a)]
  apply congrArg tensor
  funext e
  exact output_mixture T.C (T.B.noisy e).1

lemma perfect_word {a : T.World} (h : T.healthy a) : T.wordState a = T.perfect := by
  apply congrArg (tensor (D:=fun _ : Link v => Pair T.Bits))
  funext e
  have h1 := (count_proj Prod.fst rfl (a e)).trans (h e)
  have h2 := (count_proj Prod.snd rfl (a e)).trans (h e)
  rw [result,remainingX,remainingY,T.syndromes.1 _ h1,T.syndromes.2 _ h2,word_double,word_double]

/-- A deliberately adversarial semantics. The *entire* output can be
replaced by any normalized state on any faulty hidden Bell word. Good
words run the compiled circuit. No measurement of this flag occurs. -/
def Adverse (O : T.World → Op (T.Sites → Product D)) :=
  (∀ a, State (O a)) ∧ ∀ a, T.healthy a → O a = T.ideal

def meanOutput (O : T.World → Op (T.Sites → Product D)) := ∑ a, T.weightOf a • O a

theorem resilience {O : T.World → Op (T.Sites → Product D)} (h : T.Adverse O) :
    State (T.meanOutput O) ∧
    close (T.meanOutput O) T.ideal (Fintype.card (Link v) * (3/4:ℝ)^T.k) :=
  ⟨mixture_state _ _ T.weight_nonnegative T.total_weight h.1,
   mixture_close _ _ T.weight_nonnegative T.total_weight h.1 T.ideal_state T.healthy h.2 T.failure_bound⟩

end Recipe



end Marginal.Seed
end

/-! A stronger output guarantee without a response hypothesis.
The compiler constructs the protocol before an arbitrary adversary
replaces all outputs on every erroneous syndrome branch. The good
event is a property of the hidden input, not a postselection. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {L A : Type} [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Zero (D i)]
  {π : L → L} {v : Product D → ℂ} {w : ∀ c, Local π D c → ℂ}

variable {S : Source (Product D)} {r : ℝ}

def Recipe.Guarantees (T : Recipe S v) (ε : ℝ) :=
  ∀ O, T.Adverse O → State (T.meanOutput O) ∧
    close (T.meanOutput O) (pure (repeated T.Sites v)) ε

theorem Recipe.guarantee (T : Recipe S v) (hv : UnitVec v) {ε : ℝ}
    (hs : T.Safe ε) : T.Guarantees ε := by
  obtain ⟨t,ht,ht1,hk,h,he⟩ := hs
  intro O hO
  obtain ⟨hz,ho⟩ := T.resilience hO
  have hp := close_of_infidelity (unit_repeated T.Sites hv) T.ideal_state ht ht1 h
  exact ⟨hz,close_weaken (close_add ho hp) (by nlinarith)⟩

/-- For *any* source-block menu, a constructive protocol at the same
finite rate. No simulator, no ideal-resource feasibility, no external
monotone or auxiliary conversion assumption. -/
theorem marginal_to_products (hv : UnitVec v) (h : averageRate S v r) :
    ∀ ε η : ℝ, 0 < ε → 0 < η →
    ∃ k₀ : ℕ, 0<k₀ ∧ ∀ k ≥ k₀, ∃ T : Recipe S v,
      (r-η)*T.cost < Fintype.card T.Sites ∧ k ≤ T.cost ∧
      k ≤ Fintype.card T.Sites ∧ T.Guarantees ε ∧ T.Robust ε := by
  intro ε η he hη
  obtain ⟨k,hh,hh'⟩ := compile_at_scale hv (average_defect hv h) ε η he hη
  refine ⟨k,hh,?_⟩
  intro n hn
  obtain ⟨T,h1,h2,h3,h4⟩ := hh' n hn
  exact ⟨T,h1,h2,h3,T.guarantee hv h4,T.from_safe hv h4⟩


end Marginal.Seed
end

/-! Finite channels with their actual branch operators. Branches are
discarded only at the outer boundary. No posterior renormalization. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Wire
open Marginal.Seed
variable {X Y Z U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

structure Step (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] where
  B : Type
  [fin : Fintype B]
  K : B → Matrix Y X ℂ
  tp : ∑ i, (K i)ᴴ * K i = 1
attribute [instance] Step.fin

def Step.run (F : Step X Y) := action F.K
def Step.toOps (F : Step X X) : Ops X := ⟨F.B,F.K,F.tp⟩
def OpsStep (F : Ops X) : Step X X := ⟨F.Index,F.K,F.full⟩

lemma Step.physical (F : Step X Y) : Process F.run := process_kraus F.K F.tp

def single (K : Matrix Y X ℂ) (h : Kᴴ*K = 1) : Step X Y where
  B := Unit
  K _ := K
  tp := by simpa using h

lemma single_run (K : Matrix Y X ℂ) (h : Kᴴ*K = 1) (ρ : Op X) :
    (single K h).run ρ = substate K ρ := by
  change (∑ _i : Unit, substate K ρ) = _
  rw [Fintype.sum_unique]

def idle (X : Type) [Fintype X] [DecidableEq X] : Step X X := single 1 (by simp)

@[simp] lemma idle_run : (idle X).run = id := by
  funext ρ;rw [idle,single_run];simp [substate]

def seq (F : Step X Y) (G : Step Y Z) : Step X Z where
  B := F.B × G.B
  K i := G.K i.2 * F.K i.1
  tp := by
    rw [Fintype.sum_prod_type,← F.tp]
    apply sum_congr rfl
    intro i _
    simp only [conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc]
    rw [← Matrix.sum_mul,G.tp,Matrix.one_mul]

lemma seq_run (F : Step X Y) (G : Step Y Z) : (seq F G).run = G.run ∘ F.run := by
  funext ρ
  change (∑ i : F.B × G.B, substate (G.K i.2 * F.K i.1) ρ) = _
  simp only [Step.run,action,Function.comp_apply,Fintype.sum_prod_type,substate,
    Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,Matrix.mul_assoc]
  rw [sum_comm]

def wire (e : X → Y) : Matrix Y X ℂ := Matrix.of (fun y x => if y=e x then 1 else 0)

lemma wire_apply (e : X → Y) (y : Y) (x : X) : wire e y x = if y=e x then 1 else 0 := rfl

lemma wire_right (e : X → Y) (M : Matrix Z Y ℂ) (z : Z) (x : X) :
    (M * wire e) z x = M z (e x) := by
  simp [wire,Matrix.mul_apply]

lemma wire_left (e : X → Y) (M : Matrix Y Z ℂ) (x : X) (z : Z) :
    ((wire e)ᴴ * M) x z = M (e x) z := by
  simp [wire,Matrix.mul_apply]

lemma wire_unit {e : X → Y} (h : Function.Injective e) : (wire e)ᴴ * wire e = 1 := by
  ext x y
  rw [wire_left,wire_apply,Matrix.one_apply]
  simp only [h.eq_iff]

def embed (e : X → Y) (h : Function.Injective e) : Step X Y :=
  single (wire e) (wire_unit h)

def erase (X U : Type) [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U] :
    Step (X × U) X where
  B := U
  K u := (wire (fun x => (x,u)))ᴴ
  tp := by
    ext ⟨x,u⟩ ⟨y,v⟩
    simp only [Matrix.sum_apply,conjTranspose_conjTranspose,Matrix.mul_apply,
      conjTranspose_apply,wire_apply,Prod.mk.injEq,Matrix.one_apply]
    rw [sum_eq_single u]
    · rw [sum_eq_single x]
      · simp [eq_comm,and_comm]
      · intro a _ ha;simp [Ne.symm ha]
      simp
    · intro a _ ha;simp [Ne.symm ha]
    simp

/-- Attach an auxiliary basis label to a coherent register. -/
def put (u : U) : Step X (X × U) := embed (fun x => (x,u)) (fun _ _ h => congrArg Prod.fst h)

lemma erase_run (ρ : Op (X × U)) (x y : X) :
    ((erase X U).run ρ) x y = ∑ u, ρ (x,u) (y,u) := by
  change (∑ u : U, substate ((wire (fun x : X => (x,u)))ᴴ) ρ) x y = _
  simp only [Matrix.sum_apply,substate,conjTranspose_conjTranspose,wire_right,wire_left]



end Marginal.Wire
end

/-! A channel whose branch family reduces to one isometry plus zero
branches on clean links is exact even in the presence of an arbitrary
reference. The property is stable under simultaneous local calls. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Wire
open Marginal.Seed
variable {X Y Z U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

def Hot (F : Step X Y) (M : Matrix Y X ℂ) :=
  ∃ b : F.B, F.K b = M ∧ ∀ j : F.B, j ≠ b → F.K j = 0

lemma single_hot (K : Matrix Y X ℂ) (h : Kᴴ*K=1) : Hot (single K h) K :=
  ⟨(),rfl,fun j hn => False.elim (hn (Subsingleton.elim (α:=Unit) j ()))⟩

lemma embed_hot (e : X → Y) (h : Function.Injective e) : Hot (embed e h) (wire e) :=
  single_hot _ _

lemma Hot.run {F : Step X Y} {M : Matrix Y X ℂ} (h : Hot F M) :
    F.run = substate M := by
  obtain ⟨b,hb,hz⟩ := h
  funext ρ
  rw [Step.run,action,sum_eq_single b]
  · rw [hb]
  · intro i _ hi;rw [hz i hi,substate,Matrix.zero_mul,Matrix.zero_mul]
  simp

lemma Hot.clean {F : Step X X} (h : Hot F 1) : F.run = id := by
  rw [h.run];funext ρ;simp [substate]

lemma Hot.chain {F : Step X Y} {G : Step Y Z} {M : Matrix Y X ℂ} {N : Matrix Z Y ℂ}
    (hF : Hot F M) (hG : Hot G N) : Hot (seq F G) (N*M) := by
  obtain ⟨b,hb,hb'⟩ := hF
  obtain ⟨c,hc,hc'⟩ := hG
  refine ⟨(b,c),?_,?_⟩
  · change G.K c * F.K b = _;rw [hb,hc]
  rintro ⟨i,j⟩ hi
  change G.K j * F.K i = _
  by_cases he : i=b
  · have hn : j≠c := fun h => hi (Prod.ext he h)
    rw [hc' j hn,Matrix.zero_mul]
  rw [hb' i he,Matrix.mul_zero]

lemma Hot.append {F : Step X Y} {G : Step Y Y} {M : Matrix Y X ℂ}
    (hF : Hot F M) (hG : Hot G 1) : Hot (seq F G) M := by
  simpa only [Matrix.one_mul] using hF.chain hG

lemma Hot.prepend {F : Step X X} {G : Step X Y} {M : Matrix Y X ℂ}
    (hF : Hot F 1) (hG : Hot G M) : Hot (seq F G) M := by
  simpa only [Matrix.mul_one] using hF.chain hG

lemma wire_comp (e : X → Y) (f : Y → Z) : wire f * wire e = wire (f ∘ e) := by
  ext a b;rw [wire_right];rfl

lemma Hot.perm {F : Step X Y} {G : Step Y Z} {e : X → Y} {f : Y → Z}
    (hF : Hot F (wire e)) (hG : Hot G (wire f)) : Hot (seq F G) (wire (f ∘ e)) := by
  rw [← wire_comp]; exact hF.chain hG

lemma wire_id (X : Type) [Fintype X] [DecidableEq X] : wire (id : X → X) = 1 := by
  ext x y;rw [wire_apply,Matrix.one_apply];rfl

variable {L : Type} [Fintype L] [DecidableEq L] {D : L → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

def simultaneous (F : ∀ i, Step (D i) (D i)) : Step (Product D) (Product D) :=
  OpsStep (parallel (D:=D) (fun i => (F i).toOps))

theorem simultaneous_hot (F : ∀ i, Step (D i) (D i)) (h : ∀ i, Hot (F i) 1) :
    Hot (simultaneous F) 1 := by
  choose b hc hz using h
  refine ⟨b,?_,?_⟩
  · change tensor (D:=D) (fun i => (F i).K (b i)) = _
    simp only [hc,tensor_one]
  intro j hj
  change (j : ∀ i,(F i).B) ≠ b at hj
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
  change tensor (D:=D) (fun i => (F i).K (j i)) = _
  ext x y
  rw [tensor,of_apply,Matrix.zero_apply]
  apply prod_eq_zero (mem_univ i)
  rw [hz i _ hi,Matrix.zero_apply]



end Marginal.Wire
end

/-! Coherent padding and unpadding. An invalid word, possible only in
the presence of a link fault, is mapped to a designated basis state
and its full word is retained in the discarded environment. Thus the
protocol is trace-preserving even outside the code space. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Wire
open Marginal.Seed
variable {X Y Z U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

open Marginal.Hash
open scoped Kronecker

def pad (X : Type) [Fintype X] (d : ℕ) (h : Fintype.card X ≤ 2^d) : X ↪ Word (Fin d) :=
  Function.Embedding.nonempty_of_card_le (by
    simpa only [Word,Fintype.card_fun,Fintype.card_fin,B,ZMod.card] using h)
    |>.some

variable [Inhabited X]

def restore (e : X ↪ Y) (y : Y) : X × Option Y := by
  classical
  exact if h : ∃ x, e x = y then (h.choose,none) else (default,some y)

lemma restore_hit (e : X ↪ Y) (x : X) : restore e (e x) = (x,none) := by
  classical
  have h : ∃ a, e a = e x := ⟨x,rfl⟩
  rw [restore,dif_pos h,e.injective h.choose_spec]

lemma restore_injective (e : X ↪ Y) : Function.Injective (restore e) := by
  classical
  intro x y he
  have hl (z : Y) : (restore e z).2.getD (e (restore e z).1) = z := by
    rw [restore]
    split
    · rename_i h; exact h.choose_spec
    · rfl
  rw [← hl x,he,hl y]

def unpad (e : X ↪ Y) : Step Y X :=
  seq (embed (restore e) (restore_injective e)) (erase X (Option Y))

def send (e : X ↪ Y) (W : Step Y Y) := seq (seq (embed e e.injective) W) (unpad e)

lemma send_clean (e : X ↪ Y) {W : Step Y Y} (h : Hot W 1) : Hot (send e W) 1 := by
  let m := seq (embed e e.injective) W
  obtain ⟨u,hu,hu'⟩ := (embed_hot e e.injective).append h
  let R := wire (restore e)
  have hx (t : Option Y) :
      ((wire (fun x : X => (x,t)))ᴴ * R) * wire e = if t=none then 1 else 0 := by
    rw [Matrix.mul_assoc]
    ext x y
    rw [wire_left,wire_right]
    by_cases ht : t=none <;> simp [R,wire_apply,restore_hit,ht,Matrix.one_apply]
  refine ⟨(u,(),none),?_,?_⟩
  · change ((wire (fun x : X => (x,(none:Option Y))))ᴴ * R) * m.K u = _
    rw [show m.K u = wire e from hu,hx,if_pos rfl]
  rintro ⟨i,⟨unit,t⟩⟩ hi
  change Unit at unit
  cases unit
  change Option Y at t
  change ((wire (fun x : X => (x,t)))ᴴ * R) * m.K i = _
  by_cases hi' : i=u
  · subst i
    have ht : t ≠ none := fun e => hi (by rw [e])
    rw [show m.K u = wire e from hu,hx,if_neg ht]
  rw [show m.K i = 0 from hu' i hi',Matrix.mul_zero]

def beside (Z : Type) [Fintype Z] [DecidableEq Z] (F : Step Y Y) :
    Step (Y × Z) (Y × Z) where
  B := F.B
  K b := F.K b ⊗ₖ (1:Op Z)
  tp := by
    simp only [conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,one_mul]
    have he (f : F.B → Op Y) : ∑ i, (f i ⊗ₖ (1:Op Z)) = (∑ i, f i) ⊗ₖ (1:Op Z) := by
      ext ⟨a,b⟩ ⟨c,d⟩
      simp only [Matrix.sum_apply,kronecker_apply,Finset.sum_mul]
    rw [he,F.tp,one_kronecker_one]

lemma beside_clean {F : Step Y Y} (h : Hot F 1) (Z : Type)
    [Fintype Z] [DecidableEq Z] : Hot (beside Z F) 1 := by
  obtain ⟨b,hb,hz⟩ := h
  refine ⟨b,?_,?_⟩
  · change F.K b ⊗ₖ (1:Op Z) = _;rw [hb,one_kronecker_one]
  intro i hi
  change F.K i ⊗ₖ (1:Op Z) = _
  rw [hz i hi,zero_kronecker]

def onReg (e : Z ≃ Y × U) (F : Step Y Y) : Step Z Z :=
  seq (seq (embed e e.injective) (beside U F)) (embed e.symm e.symm.injective)

lemma onReg_clean (e : Z ≃ Y × U) {F : Step Y Y} (h : Hot F 1) :
    Hot (onReg e F) 1 := by
  have hm := ((embed_hot e e.injective).append (beside_clean h U)).perm
    (embed_hot e.symm e.symm.injective)
  have he : (e.symm ∘ e) = id := by funext z;simp
  rw [he,wire_id] at hm
  exact hm

def hop {I : Type} [Fintype I] [DecidableEq I] (f : I → Label) : Step (Word I) (Word I) :=
  single (pauli (Prod.fst ∘ f) (Prod.snd ∘ f)) (pauli_unit _ _)

theorem actual_hop {I : Type} [Fintype I] [DecidableEq I] (f : I → Label) (ρ : Op (Word I × U)) :
    (beside U (hop f)).run ρ = tele (Prod.fst ∘ f) (Prod.snd ∘ f) ρ := by
  rw [actual]
  change (∑ _i : Unit,substate (pauli (Prod.fst ∘ f) (Prod.snd ∘ f) ⊗ₖ (1:Op U)) ρ) = _
  rw [Fintype.sum_unique]
  rfl

lemma hop_clean {I : Type} [Fintype I] [DecidableEq I] : Hot (hop (0:I → Label)) 1 := by
  refine ⟨(),?_,fun j hn => False.elim (hn (Subsingleton.elim (α:=Unit) j ()))⟩
  exact pauli_clean




end Marginal.Wire
end

/-! Physical routing on fixed paths chosen before any hidden word.
Each register owns a disjoint slice of the slot array. Hop i uses
the ith layer on its edge; it never reuses another hop's Bell pair. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Wire
open Marginal.Seed
variable {X Y Z U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

open Marginal.Hash
variable {L : Type} [Fintype L] [DecidableEq L] {D : L → Type}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {v : Product D → ℂ} {π : L → L} {b s t n : ℕ}

inductive Journey (v : Product D → ℂ) (i : L) : L → ℕ → Type where
  | stay : Journey v i i 0
  | hop {j k n} : Journey v i j n → Edge v j k → Journey v i k (n+1)

theorem walk_of_path {i j : L} (h : Path (Edge v) i j n) : Nonempty (Journey v i j n) := by
  induction h with
  | here => exact ⟨.stay⟩
  | step p e ih =>
    obtain ⟨j⟩ := ih
    exact ⟨.hop j e⟩

structure Roads (v : Product D → ℂ) (π : L → L) (b : ℕ) where
  length : ∀ i j, π i = π j → ℕ
  bound : ∀ i j h, length i j h ≤ b
  trip : ∀ i j h, Journey v i j (length i j h)

def roads {b : ℕ} (h : Connects π v b) : Roads v π b where
  length i j he := (h i j he).choose
  bound i j he := (h i j he).choose_spec.1
  trip i j he := (walk_of_path (h i j he).choose_spec.2).some

abbrev Tape (v : Product D → ℂ) (s : ℕ) := Link v → ℕ → Fin s → Label

def segment (a : Tape v s) (e : Fin t ↪ Fin s) : Tape v t :=
  fun i n j => a i n (e j)

lemma segment_clean (v : Product D → ℂ) (e : Fin t ↪ Fin s) :
    segment (0 : Tape v s) e = 0 := rfl

def route {i : L} (a : Tape v t) : {j : L} → {n : ℕ} → Journey v i j n → Step (Word (Fin t)) (Word (Fin t))
  | _, _, .stay => idle _
  | _, _, @Journey.hop _ _ _ _ _ _ _ i' j' n' p e =>
    seq (route a p) (hop (a ⟨(i',j'),e⟩ n'))

lemma route_clean {i j : L} (p : Journey v i j n) (t : ℕ) :
    Hot (route (0 : Tape v t) p) 1 := by
  induction p with
  | stay => rw [route];exact single_hot 1 (by simp)
  | hop p e ih =>
    rw [route]
    exact ih.append hop_clean

def flight (R : Roads v π b) (E : Type) [Fintype E] [DecidableEq E] [Inhabited E]
    {d : ℕ} (h : Fintype.card E ≤ 2^d) {i j : L} (he : π i = π j)
    (a : Tape v d) : Step E E :=
  send (pad E d h) (route a (R.trip i j he))

lemma flight_clean (R : Roads v π b) (E : Type) [Fintype E] [DecidableEq E] [Inhabited E]
    {d : ℕ} (h : Fintype.card E ≤ 2^d) {i j : L} (he : π i = π j) :
    Hot (flight R E h he 0) 1 := send_clean _ (route_clean _ _)

/-- Routing only consults actual, paid-for levels of the bank. An
out-of-range padding symbol can never affect a transmitted register. -/
lemma route_prefix {i j : L} (p : Journey v i j n) {a c : Tape v t}
    (h : ∀ e, ∀ k<n, a e k = c e k) : route a p = route c p := by
  induction p with
  | stay => simp only [route]
  | @hop i' j' n' p e ih =>
    rw [route,route,ih (fun f k hk => h f k (Nat.lt_succ_of_lt hk)),
      h ⟨(i',j'),e⟩ n' (Nat.lt_succ_self n')]

lemma flight_prefix (R : Roads v π b) (E : Type) [Fintype E] [DecidableEq E] [Inhabited E]
    {d : ℕ} (h : Fintype.card E ≤ 2^d) {i j : L} (he : π i = π j)
    {a c : Tape v d} (hc : ∀ e, ∀ k<b, a e k = c e k) :
    flight R E h he a = flight R E h he c := by
  unfold flight
  rw [route_prefix (R.trip i j he) (a:=a) (c:=c)
      (fun f k hk => hc f k (lt_of_lt_of_le hk (R.bound i j he)))]



end Marginal.Wire
end

/-! Compression of an ideal family into designated branches is enough:
trace preservation forces all other branches to vanish. This avoids
any assumption that errors or discarded registers can be detected. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Wire
open Marginal.Seed
variable {X Y Z U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]


variable {I J : Type}

def Contains (F : Step X Y) (K : I → Matrix Y X ℂ) :=
   ∃ e : I ↪ F.B, ∀ i, F.K (e i) = K i

lemma Contains.all (F : Step X Y) : Contains F F.K :=
   ⟨Function.Embedding.refl _,fun _ => rfl⟩

lemma Hot.contains {F : Step X Y} {M : Matrix Y X ℂ} (h : Hot F M) :
    Contains F (fun _ : Unit => M) := by
  obtain ⟨b,hb,_⟩ := h
  exact ⟨⟨fun _ => b,fun _ _ _ => Subsingleton.elim ..⟩,fun _ => hb⟩

lemma Contains.initial {F : Step X Y} {G : Step Y Z} {M : Matrix Y X ℂ} {N : I → Matrix Z Y ℂ}
    (hF : Hot F M) (hG : Contains G N) :
    Contains (seq F G) (fun i => N i * M) := by
  obtain ⟨b,hb,_⟩ := hF
  obtain ⟨e,he⟩ := hG
  refine ⟨⟨fun i => (b,e i),fun i j h => e.injective (congrArg Prod.snd h)⟩,?_⟩
  intro i
  change G.K (e i) * F.K b = _
  rw [hb,he]

lemma Contains.final {F : Step X Y} {G : Step Y Z} {M : I → Matrix Y X ℂ} {N : Matrix Z Y ℂ}
    (hF : Contains F M) (hG : Hot G N) :
    Contains (seq F G) (fun i => N * M i) := by
  obtain ⟨b,hb,_⟩ := hG
  obtain ⟨e,he⟩ := hF
  refine ⟨⟨fun i => (e i,b),fun i j h => e.injective (congrArg Prod.fst h)⟩,?_⟩
  intro i
  change G.K b * F.K (e i) = _
  rw [hb,he]

lemma Contains.chain {F : Step X Y} {G : Step Y Z} {M : I → Matrix Y X ℂ} {N : J → Matrix Z Y ℂ}
    (hF : Contains F M) (hG : Contains G N) :
    Contains (seq F G) (fun p : I × J => N p.2 * M p.1) := by
  obtain ⟨e,he⟩ := hF
  obtain ⟨f,hf⟩ := hG
  refine ⟨e.prodMap f,?_⟩
  intro i
  change G.K (f i.2) * F.K (e i.1) = _
  rw [he,hf]

lemma Contains.reindex {F : Step X Y} {M : I → Matrix Y X ℂ} (h : Contains F M)
    (e : J ↪ I) : Contains F (M ∘ e) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨e.trans f,fun j => hf (e j)⟩

lemma Contains.only [Fintype I] {F : Step X Y} {K : I → Matrix Y X ℂ} (h : Contains F K)
    (ht : ∑ i, (K i)ᴴ * K i = 1) : F.run = action K := by
  classical
  obtain ⟨e,he⟩ := h
  let s := univ.map e
  have hm : ∑ i ∈ s, (F.K i)ᴴ * F.K i = 1 := by
    rw [show s = univ.map e from rfl,sum_map]
    simp only [he,ht]
  have hc : ∑ i ∈ sᶜ, (F.K i)ᴴ * F.K i = 0 := by
    have hs := sum_compl_add_sum s (fun i => (F.K i)ᴴ * F.K i)
    rw [hm,F.tp] at hs
    exact add_right_cancel (hs.trans (zero_add _).symm)
  have hz : ∀ i ∈ sᶜ, F.K i = 0 := by
    intro i hi
    exact conjTranspose_mul_self_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun j _ => (posSemidef_conjTranspose_mul_self (F.K j)).nonneg)).mp hc i hi)
  funext ρ
  rw [Step.run,action,← sum_compl_add_sum s]
  have hh : ∑ i ∈ sᶜ, substate (F.K i) ρ = 0 :=
    sum_eq_zero (fun i hi => by rw [hz i hi,substate,Matrix.zero_mul,Matrix.zero_mul])
  rw [hh,zero_add,show s = univ.map e from rfl,sum_map]
  simp only [he,action]


end Marginal.Wire
end

/-! Local instruments acting on a port controlled by an address. The
other registers remain in place. Trace preservation holds for arbitrary
input, including faults in the address and site transports. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Wire
open Marginal.Seed
variable {X Y Z U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]


open scoped Kronecker
variable {I : Type} [Fintype I]

def ctrl (T : X → Op Y) : Op (X × Y) :=
  Matrix.of fun u w => if u.1=w.1 then T u.1 u.2 w.2 else 0

lemma ctrl_mul (T P : X → Op Y) :
    ctrl T * ctrl P = ctrl (fun x => T x * P x) := by
  ext ⟨x,y⟩ ⟨z,w⟩
  by_cases h : x=z
  · subst z
    simp [Matrix.mul_apply,ctrl,Fintype.sum_prod_type,ite_mul]
  simp [Matrix.mul_apply,ctrl,Fintype.sum_prod_type,ite_mul,h]

lemma ctrl_star (T : X → Op Y) : (ctrl T)ᴴ = ctrl (fun x => (T x)ᴴ) := by
  ext ⟨x,y⟩ ⟨z,w⟩
  by_cases h : x=z
  · subst z;simp [ctrl]
  simp [ctrl,h,Ne.symm h]

lemma ctrl_tp (T : I → X → Op Y) (h : ∀ x, ∑ i, (T i x)ᴴ * T i x = 1) :
    ∑ i, (ctrl (T i))ᴴ * ctrl (T i) = 1 := by
  simp only [ctrl_star,ctrl_mul]
  ext ⟨x,y⟩ ⟨z,w⟩
  by_cases he : x=z
  · subst z
    simpa only [Matrix.sum_apply,ctrl,of_apply,if_true,Matrix.one_apply,Prod.mk.injEq,true_and]
      using congrArg (fun M : Op Y => M y w) (h x)
  simp [ctrl,Matrix.sum_apply,he,Matrix.one_apply]

def hub (T : I → X → Op Y) (h : ∀ x, ∑ i, (T i x)ᴴ * T i x = 1) :
    Step (X × Y) (X × Y) := ⟨I,ctrl ∘ T,ctrl_tp T h⟩

lemma hub_contains (T : I → X → Op Y) (h : ∀ x, ∑ i, (T i x)ᴴ * T i x = 1)
    (Z : Type) [Fintype Z] [DecidableEq Z] :
    Contains (beside Z (hub T h)) (fun i => ctrl (T i) ⊗ₖ (1:Op Z)) :=
  ⟨Function.Embedding.refl I,fun _ => rfl⟩

open Marginal.Physical

variable [Zero Y]

lemma reset_complete (W : Op Y) (hW : Wᴴ * W = 1) :
    ∑ y, (resetGate W y)ᴴ * resetGate W y = 1 := by
  have hg : ∑ y : Y, (Matrix.single y y (1:ℂ)) = (1:Op Y) := by
    ext x z
    simp [Matrix.sum_apply,Matrix.single_apply,Matrix.one_apply,ite_and,eq_comm]
  have he (y : Y) : (resetGate W y)ᴴ * resetGate W y = W * Matrix.single y y 1 * Wᴴ := by
    rw [resetGate,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      conjTranspose_single,star_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W,hW,Matrix.one_mul,← Matrix.mul_assoc (Matrix.single y 0 (1:ℂ))]
    simp [Matrix.single_mul_single_same,Matrix.mul_assoc]
  simp_rw [he]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,hg,Matrix.mul_one]
  exact mul_eq_one_comm.mp hW

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
    {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Zero (D i)]
    {W : A → Op (Product D)}

lemma awake_tp (hW : ∀ i,(W i)ᴴ * W i = 1) (S : Finset A) (a : Option S) :
    ∑ _ : Unit, (loadOracle W a)ᴴ * loadOracle W a = 1 := by
  cases a with
  | none => simp [loadOracle]
  | some i => simp [loadOracle,test_unit (hW i.val)]

lemma overwrite_tp (hW : ∀ i,(W i)ᴴ * W i = 1) (S : Finset A) (a : Option S) :
    ∑ y, (postselect W y a)ᴴ * postselect W y a = 1 := by
  cases a with
  | none => simp [postselect,ite_mul]
  | some i => exact reset_complete _ (hW i.val)



end Marginal.Wire
end

/-! Slot-indexed transport, with a distinct layer for each hop on
each directed edge. Laboratories with no allocated wires need no hub. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Wire
open Marginal.Seed
open Marginal.Hash
variable {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {U : J → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {v : Product U → ℂ} {π : J → J} {b s t n d : ℕ}
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

structure Fleet (v : Product U → ℂ) (π : J → J) (b : ℕ) (L : Type) where
  R : Roads v π b
  lab : L → J
  hub : L → J
  same : ∀ i j, hub i = hub j
  within : ∀ i, π (hub i) = π (lab i)

def station (R : Roads v π b) (c : J) : Fleet v π b (Fiber π c) := by
  classical
  let center : Fiber π c → Fiber π c := fun i =>
    if h : Nonempty (Fiber π c) then h.some else i
  refine ⟨R,Subtype.val,fun i => (center i).val,?_,fun i => (center i).property.trans i.property.symm⟩
  intro i j
  have h : Nonempty (Fiber π c) := ⟨i⟩
  simp [center,h]

def slice (L : Type) [Fintype L] (d : ℕ) :
    L × Fin d ≃ Fin (Fintype.card L*d) :=
  (Equiv.prodCongr (Fintype.equivFin L) (Equiv.refl _)).trans finProdFinEquiv

def part (i : L) (d : ℕ) : Fin d ↪ Fin (Fintype.card L*d) :=
  ⟨fun x => slice L d (i,x),fun _ _ h => congrArg Prod.snd ((slice L d).injective h)⟩

lemma distinct_parts {i j : L} {x y : Fin d}
    (h : part i d x = part j d y) : i=j ∧ x=y :=
  Prod.mk.inj ((slice L d).injective h)

variable [∀ i, Inhabited (D i)]

def deliver (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d)
    (a : Tape v (Fintype.card L*d)) : Step (Product D) (Product D) :=
  simultaneous (D:=D) (fun i =>
    flight F.R (D i) (cap i) (F.within i) (segment a (part i d)))

def collect (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d)
    (a : Tape v (Fintype.card L*d)) : Step (Product D) (Product D) :=
  simultaneous (D:=D) (fun i =>
    flight F.R (D i) (cap i) (F.within i).symm (segment a (part i d)))

lemma deliver_clean (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d) :
    Hot (deliver F cap 0) 1 :=
  simultaneous_hot _ (fun i => flight_clean _ _ (cap i) (F.within i))

lemma collect_clean (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d) :
    Hot (collect F cap 0) 1 :=
  simultaneous_hot _ (fun i => flight_clean _ _ (cap i) (F.within i).symm)

def left {s t : ℕ} (a : Tape v (s+t)) : Tape v s :=
  segment a (Fin.castAddEmb t)
def right {s t : ℕ} (a : Tape v (s+t)) : Tape v t :=
  segment a (Fin.natAddEmb s)

lemma apart (i : Fin s) (j : Fin t) : Fin.castAdd t i ≠ Fin.natAdd s j := by
  intro h
  have h' : i.val = s+j.val := congrArg (fun z : Fin (s+t) => z.val) h
  omega

def shorten {s t : ℕ} (a : Tape v t) (h : s≤t) : Tape v s :=
  segment a (Fin.castLEEmb h)




end Marginal.Wire
end

/-! Layout and basis maps for distributed controlled address read.
The switch map is an involution even if the recorded copies differ. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Wire
open Marginal.Seed

open Marginal.Routing
variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
  {S : Finset A} {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  [∀ i, Zero (D i)]

abbrev Work (D : L → Type) (S : Finset A) := Option S × (A → Product D)
abbrev Scratch (D : L → Type) (S : Finset A) := (L → Option S) × Product D
abbrev Dock (D : L → Type) (S : Finset A) := Work D S × Scratch D S
abbrev Storage (D : L → Type) (S : Finset A) := (A → Product D) × (L → Option S)
abbrev Opened (D : L → Type) (S : Finset A) := (Option S × Product D) × Storage D S

def blank (D : L → Type) [∀ i,Zero (D i)] (S : Finset A) : Scratch D S := (fun _ => none,0)
def enterWork (D : L → Type) [∀ i, Zero (D i)] (S : Finset A) (x : Work D S) :
    Dock D S := (x,blank D S)

def fan (u : Dock D S) : Dock D S := (u.1,share u.1.1 u.2.1,u.2.2)
def cross (u : Dock D S) : Dock D S :=
  let z := distributed u.2.1 (u.1.2,u.2.2)
  ((u.1.1,z.1),u.2.1,z.2)

def locate : Dock D S ≃ Opened D S where
  toFun u := ((u.1.1,u.2.2),u.1.2,u.2.1)
  invFun u := ((u.1.1,u.2.1),u.2.2,u.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def addresses : Dock D S ≃ (L → Option S) × (Work D S × Product D) where
  toFun u := (u.2.1,u.1,u.2.2)
  invFun u := (u.2.1,u.1,u.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def sites : Dock D S ≃ Product D × (Work D S × (L → Option S)) where
  toFun u := (u.2.2,u.1,u.2.1)
  invFun u := (u.2.1,u.2.2,u.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma fan_pair : Function.Involutive (fan (D:=D) (S:=S)) := by
  rintro ⟨u,v,w⟩;unfold fan;dsimp;rw [unshare]

lemma switched (c : L → Option S) (w : (A → Product D) × Product D) :
    distributed c (distributed c w) = w := by
  have h (p : L) : switch (c p) ((fun i => (distributed c w).1 i p),(distributed c w).2 p) =
      (fun i => w.1 i p,w.2 p) := switch_twice (c p) (fun i => w.1 i p,w.2 p)
  apply Prod.ext
  · funext i p;exact congrFun (congrArg Prod.fst (h p)) i
  funext p;exact congrArg Prod.snd (h p)

lemma cross_pair : Function.Involutive (cross (D:=D) (S:=S)) := by
  rintro ⟨⟨a,x⟩,c,w⟩
  change ((a,(distributed c (distributed c (x,w))).1),c,
    (distributed c (distributed c (x,w))).2) = _
  rw [switched]

lemma inverse_wire {X Y : Type} [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) :
    wire e.symm = (wire e)ᴴ := by
  ext y x
  simp [wire_apply,Equiv.eq_symm_apply,eq_comm]

lemma invol_wire {X : Type} [DecidableEq X] {f : X → X} (hf : Function.Involutive f) :
    wire f = (wire f)ᴴ := inverse_wire (hf.toPerm f)

def access (D : L → Type) [∀ i, Zero (D i)] (S : Finset A) : Work D S → Opened D S :=
  locate ∘ cross ∘ fan ∘ enterWork D S

lemma access_apply (a : Option S) (x : A → Product D) :
    access D S (a,x) = ((a,(enter a x).2),(enter a x).1,fun _ => a) := by
  change ((a,(distributed (share a (fun _ : L => none)) (x,0)).2),
     (distributed (share a (fun _ : L => none)) (x,0)).1,share a (fun _ : L => none)) = _
  rw [distributed_switch,share_clean];rfl

open scoped Kronecker

theorem access_ctrl (S : Finset A) (T : Option S → Op (Product D)) (G : Option S → Op (A → Product D))
    (h : ∀ a y x, loaded a (T a) y x = G a y x) :
    (wire (access D S))ᴴ * (ctrl T ⊗ₖ (1:Op (Storage D S))) * wire (access D S) = ctrl G := by
  ext ⟨a,y⟩ ⟨b,x⟩
  rw [wire_right,wire_left,access_apply,access_apply,kronecker_apply]
  by_cases he : a=b
  · subst b
    simp only [ctrl,of_apply,if_true,Matrix.one_apply,Prod.mk.injEq,and_true,← h]
    unfold loaded
    by_cases he : (enter a y).1 = (enter a x).1 <;> simp [he]
  simp [ctrl,he]



end Marginal.Wire
end

/-! A full round in the presence of transport errors: allocate,
distribute, swap locally, collect the port, apply the local operation,
then return the port, undo swaps, reunite copies, and clean up.
All steps are trace-preserving even on a corrupted route. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Wire
set_option synthInstance.maxSize 512
open Marginal.Seed
open Marginal.Hash
variable {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {U : J → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {v : Product U → ℂ} {π : J → J} {b s t n d : ℕ}
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable {A : Type} [DecidableEq A] [Fintype A] {S : Finset A} [∀ i,Zero (D i)]
open Marginal.Routing Marginal.Physical
open scoped Kronecker

local instance supplyDefault (i : L) : Inhabited (D i) := ⟨0⟩

def addrBits (L : Type) [Fintype L] (S : Finset A) :=
  Fintype.card L * (2*level S.card+1)
def turn (L : Type) [Fintype L] (d : ℕ) (S : Finset A) :=
  addrBits L S + Fintype.card L*d

def go (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d) (S : Finset A)
    (a : Tape v (turn L d S)) : Step (Work D S) (Opened D S) :=
  let copy := onReg (addresses (D:=D) (S:=S)) (deliver (D:=fun _ => Option S) F
    (fun _ => address_qubits S) (left a))
  let data := onReg (sites (D:=D) (S:=S)) (collect F cap (right a))
  seq (seq (seq (seq (seq (put (blank D S)) (embed fan fan_pair.injective))
    copy) (embed cross cross_pair.injective)) data) (embed locate locate.injective)

def back (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d) (S : Finset A)
    (a : Tape v (turn L d S)) : Step (Opened D S) (Work D S) :=
  let copy := onReg (addresses (D:=D) (S:=S)) (collect (D:=fun _ => Option S) F
    (fun _ => address_qubits S) (left a))
  let data := onReg (sites (D:=D) (S:=S)) (deliver F cap (right a))
  seq (seq (seq (seq (seq (embed locate.symm locate.symm.injective) data)
    (embed cross cross_pair.injective)) copy) (embed fan fan_pair.injective))
    (erase (Work D S) (Scratch D S))

lemma forward (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d) (S : Finset A) :
    Hot (go F cap S 0) (wire (access D S)) := by
  let p : Hot (put (X:=Work D S) (blank D S)) (wire (enterWork D S)) :=
    embed_hot _ _
  have c := onReg_clean (addresses (D:=D) (S:=S))
    (deliver_clean (D:=fun _ => Option S) F (fun _ => address_qubits S))
  have u := onReg_clean (sites (D:=D) (S:=S)) (collect_clean F cap)
  exact ((((p.perm (embed_hot _ fan_pair.injective)).append c).perm
    (embed_hot _ cross_pair.injective)).append u).perm (embed_hot _ locate.injective)

lemma retreat (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d) (S : Finset A) :
    Contains (back F cap S 0) (fun _ : Unit => (wire (access D S))ᴴ) := by
  have c := onReg_clean (addresses (D:=D) (S:=S))
    (collect_clean (D:=fun _ => Option S) F (fun _ => address_qubits S))
  have u := onReg_clean (sites (D:=D) (S:=S)) (deliver_clean F cap)
  have p := embed_hot _ (locate (D:=D) (S:=S)).symm.injective
  have d := (((p.append u).chain (embed_hot _ cross_pair.injective)).append c).chain
    (embed_hot _ fan_pair.injective)
  have e : Contains (erase (Work D S) (Scratch D S))
      (fun _ : Unit => (wire (enterWork D S))ᴴ) :=
    ⟨⟨fun _ => blank D S,fun _ _ _ => Subsingleton.elim ..⟩,fun _ => rfl⟩
  have h := Contains.initial d e
  rw [invol_wire fan_pair,invol_wire cross_pair,inverse_wire] at h
  unfold access
  simp only [← wire_comp,conjTranspose_mul]
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

def two (L : Type) [Fintype L] (d : ℕ) (S : Finset A) := turn L d S + turn L d S
variable {I : Type} [Fintype I]

def encounter (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d) (S : Finset A)
    (T : I → Option S → Op (Product D)) (h : ∀ a, ∑ i, (T i a)ᴴ * T i a = 1)
    (a : Tape v (two L d S)) : Step (Work D S) (Work D S) :=
  seq (seq (go F cap S (left a)) (beside (Storage D S) (hub T h)))
    (back F cap S (right a))

lemma opened_clean (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d) (S : Finset A)
    (T : I → Option S → Op (Product D)) (h : ∀ a, ∑ i, (T i a)ᴴ * T i a = 1)
    (G : I → Option S → Op (A → Product D))
    (ht : ∀ i a y x, loaded a (T i a) y x = G i a y x) :
    Contains (encounter F cap S T h 0) (fun i => ctrl (G i)) := by
  have k := Contains.initial (forward F cap S) (hub_contains T h (Storage D S))
  have hk := k.chain (retreat F cap S)
  let e : I ↪ I × Unit := ⟨fun i => (i,()),fun _ _ h => congrArg Prod.fst h⟩
  have he := hk.reindex e
  have hg (i : I) := access_ctrl S (T i) (G i) (ht i)
  simp only [Matrix.mul_assoc] at hg
  simp only [e,Function.comp_apply,hg] at he
  exact he




end Marginal.Wire
end

/-! Pure address preparation and address reflection are local.
Column matrices track an arbitrary entangled input, so this calculation
applies without measuring the data at any stage. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Wire
open Marginal.Seed
variable {X Y Z U V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]


open scoped Kronecker
open Marginal.Physical

def column (M : X → Matrix Y Z ℂ) : Matrix (X × Y) Z ℂ :=
  Matrix.of fun x y => M x.1 x.2 y

lemma ctrl_column (T : X → Op Y) (M : X → Matrix Y Z ℂ) :
    ctrl T * column M = column (fun x => T x * M x) := by
  ext ⟨x,y⟩ z
  simp [Matrix.mul_apply,Fintype.sum_prod_type,ctrl,column,ite_mul]

lemma spin_column (A : Op X) (M : X → Matrix Y Z ℂ) :
    (A ⊗ₖ (1:Op Y)) * column M = column (fun x => ∑ a, A x a • M a) := by
  ext ⟨x,y⟩ z
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,column,Matrix.sum_apply]

lemma mode_unit (u : X → ℝ) (hu : ∑ x, u x * u x = 1) :
    ∑ x, star (u x : ℂ) * (u x : ℂ) = 1 := by
  simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    ← Complex.ofReal_sum,hu,Complex.ofReal_one]

def inputM (u : X → ℝ) (Y : Type) [DecidableEq Y] :=
  column (fun x => (u x : ℂ) • (1 : Op Y))

lemma input_unit (u : X → ℝ) (hu : ∑ x, u x * u x = 1)
    (Y : Type) [Fintype Y] [DecidableEq Y] :
    (inputM u Y)ᴴ * inputM u Y = 1 := by
  ext y z
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  by_cases h : y=z
  · subst z
    simpa [inputM,column,Matrix.one_apply] using mode_unit u hu
  simp [inputM,column,Matrix.one_apply,h,Ne.symm h]

def diffuser (u : X → ℝ) := (2:ℂ) • pureProjector (fun x => (u x : ℂ)) - 1

lemma diffuser_unit (u : X → ℝ) (hu : ∑ x, u x * u x = 1) :
    (diffuser u)ᴴ * diffuser u = 1 := by
  have h := pure_square (v:=fun x => (u x:ℂ)) (mode_unit u hu)
  change (pureProjector (fun x => (u x:ℂ))) * pureProjector (fun x => (u x:ℂ)) = pureProjector (fun x => (u x:ℂ)) at h
  have hs : (pureProjector (fun x => (u x:ℂ)))ᴴ = pureProjector (fun x => (u x:ℂ)) := pure_herm _
  rw [diffuser,conjTranspose_sub,conjTranspose_smul,hs,conjTranspose_one,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,h]
  ext x y
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,star_ofNat]
  ring

lemma diffuse_action (u : X → ℝ) (M : X → Matrix Y Z ℂ) (x : X) :
    (∑ a, diffuser u x a • M a) =
      ((2:ℂ) * u x) • (∑ b, (u b:ℂ) • M b) - M x := by
  simp only [diffuser,Matrix.sub_apply,Matrix.smul_apply,pureProjector,of_apply,
    smul_eq_mul,Complex.star_def,Complex.conj_ofReal,sub_smul,sum_sub_distrib,
    Finset.smul_sum,smul_smul,mul_assoc]
  ext y z
  simp [Matrix.sum_apply,Matrix.one_apply,ite_mul]

def readOut (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    Step (X × Y) Y where
  B := X
  K x := (wire (fun y => (x,y)))ᴴ
  tp := by
    ext ⟨x,u⟩ ⟨y,v⟩
    simp only [Matrix.sum_apply,conjTranspose_conjTranspose,Matrix.mul_apply,
      conjTranspose_apply,wire_apply,Prod.mk.injEq,Matrix.one_apply]
    by_cases h : x=y
    · subst y
      by_cases hu : u=v
      · subst v;simp [ite_and]
      simp [hu,Ne.symm hu,ite_and]
    simp [h,Ne.symm h,ite_and]

lemma read_column (M : X → Matrix Y Z ℂ) (x : X) :
    (readOut X Y).K x * column M = M x := by
  ext y z
  change ((wire (fun b : Y => (x,b)))ᴴ * column M) y z = _
  rw [wire_left];rfl



end Marginal.Wire
end

/-! A cell under arbitrary teleportation faults. In particular no
postselection on a syndrome or on a clean work register is used. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Wire
open Marginal.Seed
open Marginal.Hash
variable {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {U : J → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {v : Product U → ℂ} {π : J → J} {b s t n d : ℕ}
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable {A : Type} [DecidableEq A] [Fintype A] {S : Finset A} [∀ i,Zero (D i)]
open Marginal.Routing Marginal.Physical
open scoped Kronecker

variable {W : A → Op (Product D)}

def pulse (S : Finset A) := address S (queries S.card)

lemma pulse_unit (S : Finset A) : ∑ a, pulse S a * pulse S a = 1 :=
  address_unit S _ (by unfold queries;positivity) (by simpa using block_size S.card)

def kick (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d) (S : Finset A)
    (hW : ∀ i,(W i)ᴴ * W i = 1) (a : Tape v (two L d S)) :=
  seq (encounter F cap S (fun _ : Unit => loadOracle W) (awake_tp hW S) a)
    (beside (A → Product D) (single _ (diffuser_unit (pulse S) (pulse_unit S))))

lemma kick_clean (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d) (S : Finset A)
    (hW : ∀ i,(W i)ᴴ * W i = 1) :
    Contains (kick F cap S hW 0) (fun _ : Unit =>
      (diffuser (pulse S) ⊗ₖ (1:Op (A → Product D))) * ctrl (oracle (S:=S) W)) := by
  have u := opened_clean F cap S (fun _ : Unit => loadOracle W)
    (awake_tp hW S) (fun _ : Unit => oracle W) (fun _ a y x => load_oracle_exact W a x y)
  have he : Hot (beside (A → Product D) (single _ (diffuser_unit (pulse S) (pulse_unit S))))
      (diffuser (pulse S) ⊗ₖ (1:Op (A → Product D))) :=
    ⟨(),rfl,fun j hn => False.elim (hn (Subsingleton.elim (α:=Unit) j ()))⟩
  exact u.final he

def search (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d) (S : Finset A)
    (hW : ∀ i,(W i)ᴴ * W i = 1) (n : ℕ) :
    Tape v (two L d S * n) → Step (A → Product D) (Work D S) :=
  match n with
  | 0 => fun _ => single _ (input_unit (pulse S) (pulse_unit S) (A → Product D))
  | n+1 => fun a =>
    seq (search F cap S hW n (left (s:=two L d S*n) (t:=two L d S) a))
       (kick F cap S hW (right (s:=two L d S*n) (t:=two L d S) a))

lemma search_clean (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d) (S : Finset A)
    (hW : ∀ i,(W i)ᴴ * W i = 1) (n : ℕ) :
    Contains (search F cap S hW n 0)
      (fun _ : Unit => column (live W (pulse S) n)) := by
  induction n with
  | zero =>
    rw [search]
    exact (single_hot _ _).contains
  | succ n ih =>
    have h := ih.chain (kick_clean F cap S hW)
    let e : Unit ↪ Unit × Unit := ⟨fun _ => ((),()),fun _ _ _ => Subsingleton.elim ..⟩
    have h' := h.reindex e
    have hx :
        ((diffuser (pulse S) ⊗ₖ (1 : Op (A → Product D))) * ctrl (oracle (S:=S) W)) *
          column (live W (pulse S) n) = column (live W (pulse S) (n+1)) := by
      rw [Matrix.mul_assoc,ctrl_column,spin_column]
      apply congrArg column
      funext x
      rw [diffuse_action,live]
    rw [search]
    simp only [e,Function.comp_apply,hx] at h'
    exact h'

def costCell (L : Type) [Fintype L] (d : ℕ) (S : Finset A) :=
  two L d S * queries S.card + two L d S

def implementCell (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d) (S : Finset A)
    (hW : ∀ i,(W i)ᴴ * W i = 1) (a : Tape v (costCell L d S)) :=
  seq (seq (search F cap S hW (queries S.card) (left a))
     (encounter F cap S (postselect W) (overwrite_tp hW S) (right a)))
     (readOut (Option S) (A → Product D))

lemma ideal_contains (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d) (S : Finset A)
    (hW : ∀ i,(W i)ᴴ * W i = 1) :
    Contains (implementCell F cap S hW 0) (fun p : Option S × Product D => branch S W p.1 p.2) := by
  have h := (search_clean F cap S hW (queries S.card)).chain
    (opened_clean F cap S (postselect W) (overwrite_tp hW S) (overwrite W)
       (fun i a y x => reset_exact W i a x y))
  let e : Option S × Product D ↪ (Unit × Product D) × Option S :=
    ⟨fun p => (((),p.2),p.1),fun x y h =>
      Prod.ext (congrArg Prod.snd h) (congrArg (fun z => z.1.2) h)⟩
  have k : Contains (readOut (Option S) (A → Product D))
      (fun a : Option S => (readOut (Option S) (A → Product D)).K a) :=
    ⟨Function.Embedding.refl _,fun _ => rfl⟩
  have he := (h.chain k).reindex e
  simp only [e,Function.comp_apply,ctrl_column,read_column] at he
  exact he

theorem clean_cell (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d) (S : Finset A)
    (hW : ∀ i,(W i)ᴴ * W i = 1) :
    (implementCell F cap S hW 0).run = cellChannel W S := by
  have ht : ∑ p : Option S × Product D, (branch S W p.1 p.2)ᴴ * branch S W p.1 p.2 = 1 := by
    simp only [compiled hW]
    exact (decodedOps hW (patch (H:=Product D) S)).full
  rw [(ideal_contains F cap S hW).only ht]
  funext ρ
  rw [Marginal.Seed.action,Fintype.sum_prod_type]
  rfl

lemma cost_bound (L : Type) [Fintype L] (d : ℕ) (S : Finset A) :
    costCell L d S ≤ 2*traffic (Fintype.card L) d S.card := by
  have hq : 1 ≤ queries S.card := Nat.one_le_iff_ne_zero.mpr (by unfold queries; positivity)
  unfold costCell two turn addrBits traffic
  have hx := Nat.mul_le_mul_left (2*Fintype.card L*(2*level S.card+1)) hq
  nlinarith only [hx,Nat.zero_le (Fintype.card L*d*queries S.card),Nat.zero_le (Fintype.card L*d)]



end Marginal.Wire
end

/-! Public randomness, including the possibility of arbitrary
continuation maps on each outcome. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Wire
open Marginal.Seed

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [Nonempty I]

def factor (I : Type) [Fintype I] := (Real.sqrt (Fintype.card I):ℂ)⁻¹
lemma factor_sq (I : Type) [Fintype I] : star (factor I) * factor I = (Fintype.card I:ℂ)⁻¹ := by
  have hs : (Real.sqrt (Fintype.card I):ℂ)^2 = (Fintype.card I:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (Fintype.card I : ℝ) by positivity)
  simp only [factor,star_inv₀,Complex.star_def,Complex.conj_ofReal,← sq,inv_pow,hs]

def draw (F : I → Step X X) : Step X X where
  B := Σ i, (F i).B
  K b := factor I • (F b.1).K b.2
  tp := by
    rw [Fintype.sum_sigma]
    simp only [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,factor_sq,← Finset.smul_sum,Step.tp]
    have h : (Fintype.card I:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,mul_comm (factor I) _,factor_sq,inv_mul_cancel₀ h,one_smul]

lemma draw_run (F : I → Step X X) :
    (draw F).run = Marginal.Physical.average (fun i => (F i).run) := by
  funext ρ
  change (∑ j : Σ i, (F i).B, substate (factor I • (F j.1).K j.2) ρ) = _
  rw [Fintype.sum_sigma,Marginal.Physical.average,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [Step.run,action,Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  simp only [substate,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    mul_comm (factor I) (star (factor I)),factor_sq]


end Marginal.Wire
end

/-! A fixed executable protocol. A program may branch on public coins,
but *neither* the program nor the choice of its instructions receives
the hidden tape. The tape indexes channel noise in the semantics. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Wire
open Marginal.Seed
open Marginal.Hash
variable {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {U : J → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {v : Product U → ℂ} {π : J → J} {b s t n d : ℕ}
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable {A : Type} [DecidableEq A] [Fintype A] {S : Finset A} [∀ i,Zero (D i)]
open Marginal.Routing Marginal.Physical
open scoped Kronecker

variable {W : A → Op (Product D)}

inductive Command (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d)
    (hW : ∀ i,(W i)ᴴ * W i = 1) : ℕ → Type 1 where
  | skip : Command F cap hW 0
  | cell (S : Finset A) : Command F cap hW (traffic (Fintype.card L) d S.card)
  | sequence {s t : ℕ} : Command F cap hW s → Command F cap hW t → Command F cap hW (s+t)
  | random {s : ℕ} (I : Type) (fi : Fintype I) (ni : Nonempty I) :
      (I → Command F cap hW s) → Command F cap hW s
  | resize {s t : ℕ} : s ≤ t → Command F cap hW s → Command F cap hW t

variable {F : Fleet v π b L} {cap : ∀ i, Fintype.card (D i) ≤ 2^d}
    {hW : ∀ i,(W i)ᴴ * W i = 1}

def joinTape {u w : ℕ} (a : Tape v (2*(u+w))) : Tape v (2*u+2*w) :=
  shorten a (Nat.mul_add 2 u w).ge

def execute : {n : ℕ} → Command F cap hW n →
    Tape v (2*n) → Step (A → Product D) (A → Product D)
  | _, .skip, _ => idle _
  | _, .cell S, a => implementCell F cap S hW (shorten a (cost_bound L d S))
  | _, .sequence x y, a =>
    seq (execute x (left (joinTape a))) (execute y (right (joinTape a)))
  | _, .random I fi ni f, a =>
    letI := fi
    letI := ni
    draw (I:=I) (fun i => execute (f i) a)
  | _, .resize h x, a => execute x (shorten a (Nat.mul_le_mul_left _ h))

theorem build_command (F : Fleet v π b L) (cap : ∀ i, Fintype.card (D i) ≤ 2^d)
    (hW : ∀ i,(W i)ᴴ * W i = 1)
    {P : Op (A → Product D) → Op (A → Product D)}
    (h : Circuit W (Fintype.card L) d n P) :
    ∃ C : Command F cap hW n, (execute C 0).run = P := by
  induction h with
  | idle =>
    refine ⟨.skip,?_⟩
    rw [execute];exact Wire.idle_run (X:=A → Product D)
  | cell S =>
    refine ⟨.cell S,?_⟩
    rw [execute]
    exact clean_cell F cap S hW
  | seq _ _ ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    refine ⟨.sequence x y,?_⟩
    rw [execute,seq_run];exact congrArg₂ Function.comp hy hx
  | draw G j _ h =>
    choose f hf using h
    refine ⟨.random _ inferInstance inferInstance f,?_⟩
    rw [execute,draw_run];simp_rw [hf]
  | budget h _ ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨.resize h x,?_⟩
    rw [execute];exact hx



end Marginal.Wire
end

/-! Preserving entanglement across the laboratories: equality of
channels on all matrices, tensored to arbitrarily correlated inputs. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Wire
open Marginal.Seed

variable {L A : Type} [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

lemma parallel_product (F : ∀ i, Ops (D i)) (M : ∀ i, Op (D i)) :
    (parallel F).run (tensor M) = tensor (fun i => (F i).run (M i)) := by
  change (∑ p : ∀ i,(F i).Index, substate (togetherK F p) (tensor M)) = _
  simp only [togetherK,substate,tensor_star,tensor_mul]
  ext x y
  simp only [tensor,Ops.run,substate,of_apply,Matrix.sum_apply]
  rw [Fintype.prod_sum]

lemma tensor_entry (x y : Product D) : Matrix.single x y (1:ℂ) =
    tensor (D:=D) (E:=D) (fun i => Matrix.single (x i) (y i) (1:ℂ)) := by
  ext z w
  simp only [tensor,of_apply,Matrix.single_apply,Fintype.prod_ite_zero,prod_const_one,
    forall_and,funext_iff]

lemma run_sum (F : Ops A) {I : Type} [Fintype I] (f : I → Op A) :
    F.run (∑ i, f i) = ∑ i, F.run (f i) := by
  simp only [Ops.run,substate,Matrix.mul_sum,Matrix.sum_mul]
  rw [sum_comm]

lemma run_smul (F : Ops A) (c : ℂ) (M : Op A) :
    F.run (c • M) = c • F.run M := by
  simp only [Ops.run,substate,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

theorem parallel_eq {F G : ∀ i, Ops (D i)} (h : ∀ i, (F i).run = (G i).run) :
    (parallel F).run = (parallel G).run := by
  funext M
  rw [matrix_eq_sum_single M,run_sum,run_sum]
  apply sum_congr rfl;intro x _
  rw [run_sum,run_sum]
  apply sum_congr rfl;intro y _
  rw [show Matrix.single x y (M x y) = M x y • Matrix.single x y (1:ℂ)
        by simp,run_smul,run_smul,tensor_entry,parallel_product,parallel_product]
  simp_rw [h]


end Marginal.Wire
end

/-! Physical Bell inventory. A world is unobserved: it is merely a term
in a convex decomposition of the actual decoded density operator. The
assignment of a pair to every charged bit-hop is injective *before* the
world and the public coins are chosen. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed.Recipe
open Marginal.Seed

open Marginal.Hash Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
  {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Zero (D i)]
  {v : Product D → ℂ} {S : Source (Product D)} (T : Recipe S v)


abbrev Ticket := Σ c : L, Fin (2 * (T.P c).slots)

lemma ticket_number : Fintype.card T.Ticket = 2*uses T.P := by
  simp only [Ticket,Fintype.card_sigma,Fintype.card_fin,uses,Finset.mul_sum]

def number : T.Ticket ≃ Fin (2*uses T.P) :=
  Fintype.equivFinOfCardEq T.ticket_number

def location (x : T.Ticket × Fin T.b) : T.Bits := port T.enough (T.number x.1,x.2)

theorem assigned_once : Function.Injective T.location := by
  intro x y h
  have he : (T.number x.1,x.2) = (T.number y.1,y.2) := T.disjoint_ports h
  have hx := congrArg Prod.snd he
  exact Prod.ext (T.number.injective (congrArg Prod.fst he)) hx

def labelAt (a : T.World) (e : Link v) (i : T.Bits) : Label :=
  (remainingX T.C (Prod.fst ∘ a e) i,remainingY T.C (Prod.snd ∘ a e) i)

lemma pair_factor (a : T.World) (e : Link v) :
    result T.C (a e) = relabel (positions T.Bits)
      (tensor (D:=fun _ : T.Bits => Two) (fun i => phi (T.labelAt a e i))) := by
  ext x y
  exact (tensor_phi (T.labelAt a e) x y).symm

theorem stock_factor (a : T.World) :
    T.wordState a = tensor (D:=fun _ : Link v => Pair T.Bits)
      (fun e => relabel (positions T.Bits)
        (tensor (D:=fun _ : T.Bits => Two) (fun i => phi (T.labelAt a e i)))) := by
  unfold wordState
  apply congrArg tensor
  funext e;exact T.pair_factor _ e

lemma good_label {a : T.World} (h : T.healthy a) (e : Link v) (i : T.Bits) :
    T.labelAt a e i = 0 := by
  have h₁ := (count_proj Prod.fst rfl (a e)).trans (h e)
  have h₂ := (count_proj Prod.snd rfl (a e)).trans (h e)
  rw [labelAt,remainingX,remainingY,T.syndromes.1 _ h₁,T.syndromes.2 _ h₂,word_double,word_double]
  rfl

def feed (a : T.World) (c : L) : Tape v (2 * (T.P c).slots) :=
  fun e n i => if hn : n<T.b then T.labelAt a e (T.location (⟨c,i⟩,⟨n,hn⟩)) else 0

lemma feed_at (a : T.World) (c : L) (e : Link v) (j : Fin T.b)
    (i : Fin (2 * (T.P c).slots)) :
    T.feed a c e j.val i = T.labelAt a e (T.location (⟨c,i⟩,j)) := by
  rw [feed,dif_pos j.isLt]

lemma feed_healthy {a : T.World} (h : T.healthy a) (c : L) : T.feed a c = 0 := by
  funext e n i
  simp only [feed,Pi.zero_apply,T.good_label h]
  split <;> rfl




end Marginal.Seed.Recipe
end

/-! Finite operational compiler. A script consists of *fixed* routed
commands on the specified laboratories, not of output channels selected
according to the hidden fault pattern. The latter enters solely in the
calculation of what teleportation with a noisy Bell bank does. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed.Recipe
open Marginal.Seed

open Marginal.Hash Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
  {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Zero (D i)]
  {v : Product D → ℂ} {S : Source (Product D)} (T : Recipe S v)


abbrev crew (c : L) := station (roads T.routing) c
abbrev Script := ∀ c, Command (T.crew c) (T.P c).capacity (T.P c).unit (T.P c).slots

def Correct (C : T.Script) : Prop := ∀ c, (execute (C c) 0).run = (T.P c).F.run

theorem script_exists : ∃ C : T.Script, T.Correct C := by
  have hh (c : L) := build_command (T.crew c) (T.P c).capacity (T.P c).unit (T.P c).executable
  choose C h using hh
  exact ⟨C,h⟩

def through (C : T.Script) (a : T.World) (c : L) : Ops (T.Sites → Local T.π D c) :=
  (execute (C c) (T.feed a c)).toOps

def decoded (C : T.Script) (a : T.World) : Op (T.Sites → Product D) :=
  relabel (grid T.π D T.Sites).symm ((parallel (D:=fun c => T.Sites → Local T.π D c)
    (T.through C a)).run (relabel (grid T.π D T.Sites)
      (copiesOf (Fin T.repeats) T.bulk.ρ)))

def produce (C : T.Script) := T.meanOutput (T.decoded C)

lemma decoded_state (C : T.Script) (a : T.World) : State (T.decoded C a) :=
  relabel_state _ (Ops.run_state _ (relabel_state _ (copies_state _ T.bulk.state)))

lemma decoded_clean {C : T.Script} (h : T.Correct C) (a : T.World) (ha : T.healthy a) :
    T.decoded C a = T.ideal := by
  have hc (c : L) : (T.through C a c).run = (T.P c).F.run := by
    rw [through,T.feed_healthy ha c];exact h c
  rw [decoded,parallel_eq (D:=fun c => T.Sites → Local T.π D c)
    (F:=T.through C a) (G:=fun c => (T.P c).F) hc]
  rfl

lemma delivery (C : T.Script) : State (T.produce C) :=
  mixture_state _ _ T.weight_nonnegative T.total_weight (T.decoded_state C)

theorem accurate {ε : ℝ} (g : T.Guarantees ε) {C : T.Script} (h : T.Correct C) :
    close (T.produce C) (pure (repeated T.Sites v)) ε :=
  (g _ ⟨T.decoded_state C,T.decoded_clean h⟩).2




end Marginal.Seed.Recipe
end

open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
open Marginal.Seed

open Marginal.Hash Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
  {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Zero (D i)]
  {v : Product D → ℂ} {S : Source (Product D)} {r : ℝ}

  
/-- A finite protocol at every sufficiently large scale. Neither a
response routine nor any property of a postulated response is supplied
by the caller. The only inputs are arbitrary source block preparations
with the required marginal quality. -/
theorem finite_joint (hv : UnitVec v) (h : defectRate S v r) (ε η : ℝ)
    (he : 0<ε) (hη : 0<η) (N : ℕ) :
    ∃ (T : Recipe S v) (C : T.Script), N ≤ T.cost ∧ N ≤ Fintype.card T.Sites ∧
      (r-η)*T.cost < Fintype.card T.Sites ∧ State (T.produce C) ∧
      close (T.produce C) (pure (repeated T.Sites v)) ε := by
  obtain ⟨k,_,hk⟩ := compile_at_scale hv h ε η he hη
  obtain ⟨T,hh,hn,hm,hg⟩ := hk (max k N) (le_max_left ..)
  obtain ⟨C,hC⟩ := T.script_exists
  exact ⟨T,C,(le_max_right ..).trans hn,(le_max_right ..).trans hm,hh,T.delivery C,
    T.accurate (T.guarantee hv hg) hC⟩

theorem average_to_joint (hv : UnitVec v) (h : averageRate S v r) :
    ∀ ε η : ℝ, 0<ε → 0<η → ∀ N : ℕ,
    ∃ (T : Recipe S v) (C : T.Script), N ≤ T.cost ∧ N ≤ Fintype.card T.Sites ∧
      (r-η)*T.cost < Fintype.card T.Sites ∧ State (T.produce C) ∧
      close (T.produce C) (pure (repeated T.Sites v)) ε :=
  finite_joint hv (average_defect hv h)



end Marginal.Seed
end

/-! Finite classical transcripts on arbitrary finite laboratory systems.
Every laboratory makes a local instrument. Outcomes are sent classically
and can choose the continuation. Instrument branches are never normalized
in isolation. A finer Kraus label can be ignored by the continuation. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Trees
open Marginal.Seed
variable {L : Type} [Fintype L] [DecidableEq L]

structure Regs (L : Type) where
  dim : L → Type
  [fin : ∀ i, Fintype (dim i)]
  [dec : ∀ i, DecidableEq (dim i)]
attribute [instance] Regs.fin Regs.dec

abbrev Sys (X : Regs L) := Product X.dim
abbrev Out (X Y : Regs L) := Op (Sys X) → Op (Sys Y)
structure Round (X Z : Regs L) where
  labels : Regs L
  M : ∀ i, labels.dim i → Matrix (Z.dim i) (X.dim i) ℂ
  tp : ∀ i, ∑ h, (M i h)ᴴ * M i h = 1

variable {X Y Z : Regs L}

def branchOf (R : Round X Z) (h : Sys R.labels) :=
  tensor (D:=Z.dim) (E:=X.dim) (fun i => R.M i (h i))

lemma round_tp (R : Round X Z) : ∑ h, (branchOf R h)ᴴ * branchOf R h = 1 := by
  simp only [branchOf,tensor_star,tensor_mul]
  have e : (∑ h : Sys R.labels, tensor (D:=X.dim) (E:=X.dim)
        (fun i => (R.M i (h i))ᴴ * R.M i (h i))) =
      tensor (D:=X.dim) (E:=X.dim) (fun i => ∑ h, (R.M i h)ᴴ * R.M i h) := by
    ext x y
    simp only [tensor,Matrix.sum_apply,Matrix.of_apply,Fintype.prod_sum]
  rw [e];simp only [R.tp,tensor_one]

def announce (R : Round X Z) (C : Sys R.labels → Out Z Y) : Out X Y :=
  fun ρ => ∑ h, C h (substate (branchOf R h) ρ)

inductive Dialogue : (X Y : Regs L) → Out X Y → Prop where
  | halt (X : Regs L) : Dialogue X X id
  | send {X Y Z : Regs L} (R : Round X Z) (C : Sys R.labels → Out Z Y) :
      (∀ h, Dialogue Z Y (C h)) → Dialogue X Y (announce R C)

lemma prob_sum {I A : Type} [Fintype A] [DecidableEq A] [Fintype I]
    (f : I → Op A) (E : Op A) : prob (∑ i, f i) E = ∑ i, prob (f i) E := by
  simp only [prob,Matrix.sum_mul,trace_sum,Complex.re_sum]

theorem faithful {F : Out X Y} (h : Dialogue X Y F) :
    ∀ ρ, 0 ≤ ρ → 0 ≤ F ρ ∧ prob (F ρ) 1 = prob ρ 1 := by
  induction h with
  | halt => exact fun _ h => ⟨h,rfl⟩
  | send R C _ ih =>
    intro ρ hp
    have hn (i : Sys R.labels) : 0 ≤ substate (branchOf R i) ρ :=
      (hp.posSemidef.mul_mul_conjTranspose_same _).nonneg
    have hh (i : Sys R.labels) := ih i _ (hn i)
    refine ⟨sum_nonneg (fun i _ => (hh i).1),?_⟩
    rw [announce,prob_sum]
    simp only [fun i => (hh i).2]
    rw [← prob_sum]
    change prob (action (branchOf R) ρ) 1 = _
    rw [adjoint_response,response]
    simp only [Matrix.mul_one,round_tp]

variable {U D : L → Type} [∀ i,Fintype (U i)] [∀ i,DecidableEq (U i)]
    [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]

def arrays (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    (A : Type) [Fintype A] [DecidableEq A] : Regs L :=
  ⟨fun i => A → D i⟩

def order (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    (A : Type) [Fintype A] [DecidableEq A] : (A → Product D) ≃ Sys (arrays D A) where
  toFun x i a := x a i
  invFun x a i := x i a
  left_inv _ := rfl
  right_inv _ := rfl

def independently (ρ : Op (Product U)) (n : ℕ) : Op (Sys (arrays U (Fin n))) :=
  relabel (order U (Fin n)).symm (tensor (D:=fun _ : Fin n => Product U) (fun _ => ρ))

def native (ρ : Op (Product U)) (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] :
    Source (Product D) := fun A _ _ n ω =>
  ∃ F : Out (arrays U (Fin n)) (arrays D A),
    Dialogue _ _ F ∧ ω = relabel (order D A) (F (independently ρ n))

theorem native_valid {ρ : Op (Product U)} (hρ : State ρ)
    {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {ω : Op (A → Product D)}
    (h : native ρ D A n ω) : State ω := by
  obtain ⟨F,hF,rfl⟩ := h
  have h₀ : State (independently ρ n) :=
    relabel_state _ (tensor_state _ (fun _ => hρ))
  have hh := faithful hF _ h₀.1
  exact relabel_state _ ⟨hh.1,hh.2.trans h₀.2⟩


end Marginal.Trees
end

/-! Rounding from a linear subsequence to arbitrary large input sizes. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed

lemma round_for_large (r η : ℝ) (hη : 0<η) (u k₀ : ℕ) (hu : 0<u) :
    ∃ N : ℕ, ∀ n ≥ N,
      k₀ ≤ n / u ∧ u * (n / u) ≤ n ∧
      (r-η)*(n:ℝ) ≤ (r-η/2)*((u*(n/u) : ℕ):ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (|r-η| / (η/2))
  refine ⟨max k₀ m*u,?_⟩
  intro n hn
  have e : max k₀ m ≤ n/u := (Nat.le_div_iff_mul_le hu).mpr hn
  refine ⟨(le_max_left ..).trans e,Nat.mul_div_le ..,?_⟩
  have hk : (m:ℝ) ≤ ((n/u : ℕ):ℝ) := by exact_mod_cast (le_max_right k₀ m).trans e
  have hl := (div_lt_iff₀ (by positivity : 0 < η/2)).mp (hm.trans_le hk)
  have hlow := mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α:=ℝ) u)
  have hd : ((n%u : ℕ):ℝ) + (u:ℝ)*((n/u : ℕ):ℝ) = n := by
    exact_mod_cast Nat.mod_add_div n u
  have hs : ((n%u : ℕ):ℝ) ≤ u := by exact_mod_cast (Nat.mod_lt n hu).le
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self (r-η)) (Nat.cast_nonneg (α:=ℝ) (n%u))
  have h2 := mul_le_mul_of_nonneg_left hs (abs_nonneg (r-η))
  rw [Nat.cast_mul,← hd]
  nlinarith only [hlow,h1,h2]


end Marginal.Seed
end


/-! Sequential composition of adaptive instruments, linearity on
arbitrary (even non-Hermitian) matrix blocks, and chart operations. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}


lemma Dialogue.add {F : Out A B} (h : Dialogue A B F) :
    ∀ ρ σ, F (ρ+σ) = F ρ + F σ := by
  induction h with
  | halt => exact fun _ _ => rfl
  | send R C _ ih =>
    intro ρ σ
    simp only [announce,substate,Matrix.mul_add,Matrix.add_mul,ih,sum_add_distrib]

lemma Dialogue.scale {F : Out A B} (h : Dialogue A B F) :
    ∀ (c : ℂ) ρ, F (c • ρ) = c • F ρ := by
  induction h with
  | halt => exact fun _ _ => rfl
  | send R C _ ih =>
    intro c ρ
    simp only [announce,substate,Matrix.mul_smul,Matrix.smul_mul,ih,Finset.smul_sum]

def Dialogue.linear {F : Out A B} (h : Dialogue A B F) : Op (Sys A) →ₗ[ℂ] Op (Sys B) :=
  ⟨⟨F,h.add⟩,h.scale⟩

lemma Dialogue.sum {F : Out A B} (h : Dialogue A B F)
    {I : Type} [Fintype I] (ρ : I → Op (Sys A)) :
    F (∑ i, ρ i) = ∑ i, F (ρ i) := map_sum h.linear _ _

theorem Dialogue.thenDo {F : Out A B} {G : Out B C}
    (h : Dialogue A B F) (g : Dialogue B C G) : Dialogue A C (G ∘ F) := by
  induction h with
  | halt => exact g
  | send R W _ ih =>
    have he : G ∘ announce R W = announce R (fun i => G ∘ W i) := by
      funext ρ
      rw [Function.comp_apply,announce,g.sum]
      rfl
    rw [he]
    exact .send _ _ (fun i => ih i g)

variable {X Y T : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype T] [DecidableEq T]

lemma relabel_refl (ρ : Op X) :
    relabel (Equiv.refl X) ρ = ρ := rfl

lemma relabel_trans (e : X ≃ Y) (f : Y ≃ T) (ρ : Op T) :
    relabel e (relabel f ρ) = relabel (e.trans f) ρ := rfl

@[simp] lemma relabel_cancel (e : X ≃ Y) (ρ : Op X) :
    relabel e (relabel e.symm ρ) = ρ := by
  ext a b;simp [relabel]

@[simp] lemma relabel_cancel' (e : X ≃ Y) (ρ : Op Y) :
    relabel e.symm (relabel e ρ) = ρ := by
  ext a b;simp [relabel]

lemma relabel_sum (e : X ≃ Y) {I : Type} [Fintype I] (ρ : I → Op Y) :
    relabel e (∑ i, ρ i) = ∑ i, relabel e (ρ i) := by
  ext x y;simp [relabel,Matrix.sum_apply]

lemma relabel_smul (e : X ≃ Y) (c : ℂ) (ρ : Op Y) :
    relabel e (c • ρ) = c • relabel e ρ := rfl


end Marginal.Trees
end

/-! Each block of a carried reference transforms by the original
instrument, even in non-positive off-diagonal blocks. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}

abbrev Regs.pair (A B : Regs L) : Regs L := ⟨fun i => A.dim i × B.dim i⟩

def unpair (A B : Regs L) : Sys (A.pair B) ≃ Sys A × Sys B where
  toFun x := (fun i => (x i).1,fun i => (x i).2)
  invFun x := fun i => (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Round.carry (R : Round A B) (Z : Regs L) : Round (A.pair Z) (B.pair Z) where
  labels := R.labels
  M i h := R.M i h ⊗ₖ (1:Op (Z.dim i))
  tp i := by
    change (∑ h, (R.M i h ⊗ₖ (1:Op (Z.dim i)))ᴴ * (R.M i h ⊗ₖ (1:Op (Z.dim i)))) = (1:Op (A.dim i × Z.dim i))
    simp only [conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,Matrix.one_mul]
    have he (f : R.labels.dim i → Op (A.dim i)) :
        ∑ j, (f j ⊗ₖ (1:Op (Z.dim i))) = (∑ j, f j) ⊗ₖ (1:Op (Z.dim i)) := by
      ext ⟨a,b⟩ ⟨c,d⟩
      simp only [Matrix.sum_apply,kronecker_apply,Finset.sum_mul]
    rw [he,R.tp,one_kronecker_one]

lemma carry_apply (R : Round A B) (h : Sys R.labels)
    (x : Sys B) (z : Sys Z) (y : Sys A) (w : Sys Z) :
    branchOf (R.carry Z) h ((unpair B Z).symm (x,z)) ((unpair A Z).symm (y,w))
      = if z=w then branchOf R h x y else 0 := by
  change (∏ i, (R.M i (h i) ⊗ₖ (1:Op (Z.dim i))) (x i,z i) (y i,w i)) = _
  simp only [kronecker_apply,prod_mul_distrib]
  have hz : (∏ i, (1:Op (Z.dim i)) (z i) (w i)) = if z=w then 1 else 0 := by
    change (tensor (D:=Z.dim) (E:=Z.dim) (fun _ => 1)) z w = _
    rw [tensor_one,Matrix.one_apply]
  rw [hz]
  split <;> simp [branchOf,tensor]

def slab (ρ : Op (Sys (A.pair Z))) (z w : Sys Z) : Op (Sys A) :=
  ρ.submatrix (fun x => (unpair A Z).symm (x,z)) (fun y => (unpair A Z).symm (y,w))

lemma slab_enter (R : Round A B) (h : Sys R.labels)
    (ρ : Op (Sys (A.pair Z))) (x : Sys B) (z : Sys Z) (y : Sys A) (w : Sys Z) :
    (branchOf (R.carry Z) h * ρ) ((unpair B Z).symm (x,z)) ((unpair A Z).symm (y,w))
      = (branchOf R h * slab ρ z w) x y := by
  rw [Matrix.mul_apply,← Equiv.sum_comp (unpair A Z).symm,Fintype.sum_prod_type]
  simp [carry_apply,ite_mul,Matrix.mul_apply,slab]

lemma slab_substate (R : Round A B) (h : Sys R.labels)
    (ρ : Op (Sys (A.pair Z))) (z w : Sys Z) :
    slab (substate (branchOf (R.carry Z) h) ρ) z w =
      substate (branchOf R h) (slab ρ z w) := by
  ext x y
  rw [slab,submatrix_apply,substate,Matrix.mul_apply,
    ← Equiv.sum_comp (unpair A Z).symm,Fintype.sum_prod_type]
  simp only [slab_enter,conjTranspose_apply,carry_apply]
  simp [substate,mul_ite,Matrix.mul_apply,apply_ite (starRingEnd ℂ)]

def wide (Z : Regs L) (F : Out A B) : Out (A.pair Z) (B.pair Z) :=
  fun ρ => Matrix.of fun x y =>
    F (slab ρ (unpair B Z x).2 (unpair B Z y).2) (unpair B Z x).1 (unpair B Z y).1

lemma wide_halt (A Z : Regs L) : wide Z (id : Out A A) = id := rfl

lemma wide_send (Z : Regs L) (R : Round A B) (F : Sys R.labels → Out B C) :
    wide Z (announce R F) = announce (R.carry Z) (fun h => wide Z (F h)) := by
  funext ρ;ext x y
  simp only [wide,announce,of_apply,Matrix.sum_apply]
  apply sum_congr rfl; intro i _
  rw [slab_substate R i]

theorem Dialogue.carry {F : Out A B} (h : Dialogue A B F) (Z : Regs L) :
    Dialogue (A.pair Z) (B.pair Z) (wide Z F) := by
  induction h with
  | halt => exact .halt _
  | send R F _ ih =>
    rw [wide_send]
    exact .send _ _ ih


end Marginal.Trees
end

/-! A layout assigns arbitrary finite-dimensional input coordinates to
laboratories; different local orderings encode the same physical system. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]


structure Layout (L X : Type) where
  R : Regs L
  place : X ≃ Sys R

def Layout.account (P : Layout L X) (i : L) (x : X) : P.R.dim i := P.place x i

def Layout.pair (P : Layout L X) (Q : Layout L Y) : Layout L (X × Y) where
  R := P.R.pair Q.R
  place := (Equiv.prodCongr P.place Q.place).trans (unpair P.R Q.R).symm

def Layout.via (P : Layout L X) (e : Y ≃ X) : Layout L Y := ⟨P.R,e.trans P.place⟩

variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U}

def Performs (P : Layout L X) (Q : Layout L Y) (F : Op X → Op Y) :=
  ∃ g, Dialogue P.R Q.R g ∧ ∀ ρ,
    g (relabel P.place.symm ρ) = relabel Q.place.symm (F ρ)

lemma Performs.form {F : Op X → Op Y} (h : Performs P Q F) :
    Dialogue P.R Q.R (fun ρ => relabel Q.place.symm (F (relabel P.place ρ))) := by
  obtain ⟨g,d,e⟩ := h
  have he : (fun ρ => relabel Q.place.symm (F (relabel P.place ρ))) = g := by
    funext ρ;rw [← e,relabel_cancel']
  rw [he];exact d

lemma Performs.ofForm {F : Op X → Op Y}
    (h : Dialogue P.R Q.R (fun ρ => relabel Q.place.symm (F (relabel P.place ρ)))) :
    Performs P Q F :=
  ⟨_,h,fun _ => by rw [relabel_cancel]⟩

lemma Performs.idle (P : Layout L X) : Performs P P id :=
  ⟨_,.halt _,fun _ => rfl⟩

theorem Performs.thenDo {F : Op X → Op Y} {G : Op Y → Op U}
    (h : Performs P Q F) (g : Performs Q T G) : Performs P T (G ∘ F) := by
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨k,hk,ek⟩ := g
  exact ⟨_,hf.thenDo hk,fun ρ => by rw [Function.comp_apply,ef,ek];rfl⟩

lemma Performs.changed_coords {F : Op X → Op Y} (h : Performs P Q F)
    (a : U ≃ X) (b : V ≃ Y) :
    Performs (P.via a) (Q.via b) (fun ρ => Seed.relabel b (F (Seed.relabel a.symm ρ))) := by
  obtain ⟨g,d,e⟩ := h
  refine ⟨g,d,fun ρ => ?_⟩
  change g (Seed.relabel P.place.symm (Seed.relabel a.symm ρ)) =
    Seed.relabel Q.place.symm (Seed.relabel b.symm (Seed.relabel b _))
  rw [e,relabel_cancel']

def expand (U : Type) [Fintype U] [DecidableEq U] (F : Op X → Op Y)
    (ρ : Op (X × U)) : Op (Y × U) :=
  Matrix.of fun a b => F (ρ.submatrix (fun x => (x,a.2)) (fun x => (x,b.2))) a.1 b.1

theorem Performs.carry {F : Op X → Op Y} (h : Performs P Q F) (T : Layout L U) :
    Performs (P.pair T) (Q.pair T) (expand U F) := by
  refine ⟨_,h.form.carry T.R,fun ρ => ?_⟩
  have hs (z w : Sys T.R) :
      relabel P.place (slab (relabel (P.pair T).place.symm ρ) z w) =
      ρ.submatrix (fun x => (x,T.place.symm z)) (fun x => (x,T.place.symm w)) := by
    ext x y
    change ρ (P.place.symm (P.place x),T.place.symm z) (P.place.symm (P.place y),T.place.symm w) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply];rfl
  ext a b
  simp only [wide,of_apply]
  exact congrArg (fun M => relabel Q.place.symm (F M) ((unpair Q.R T.R) a).1 ((unpair Q.R T.R) b).1) (hs ((unpair Q.R T.R) a).2 ((unpair Q.R T.R) b).2)

lemma expand_single (U : Type) [Fintype U] [DecidableEq U] (K : Matrix Y X ℂ) :
    expand U (substate K) = substate (K ⊗ₖ (1:Op U)) := by
  funext ρ;ext ⟨a,z⟩ ⟨b,w⟩
  simp [expand,substate,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,apply_ite (starRingEnd ℂ)]



end Marginal.Trees
end

/-! Relabelings justified by each laboratory's local information.
A change of basis is certified only if physically local. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]


def Round.fixed (M : ∀ i, Matrix (B.dim i) (A.dim i) ℂ)
    (h : ∀ i, (M i)ᴴ * M i = 1) : Round A B where
  labels := ⟨fun _ => Unit⟩
  M i _ := M i
  tp i := by simpa using h i

lemma Dialogue.fixed (M : ∀ i, Matrix (B.dim i) (A.dim i) ℂ)
    (h : ∀ i, (M i)ᴴ * M i = 1) : Dialogue A B (substate (tensor M)) := by
  let R := Round.fixed (A:=A) (B:=B) M h
  have hh := Dialogue.send R (fun _ => id) (fun _ => .halt _)
  have e : announce R (fun _ => id) = substate (tensor M) := by
    funext ρ
    change (∑ _ : L → Unit, substate (tensor M) ρ) = _
    simp
  rw [e] at hh
  exact hh

lemma wire_symm (e : X ≃ Y) : wire e = (wire e.symm)ᴴ := by
  ext y x
  rw [wire_apply,conjTranspose_apply,wire_apply]
  simp [e.eq_symm_apply,eq_comm]

lemma wire_conj (e : X ≃ Y) : substate (wire e) = relabel e.symm := by
  funext ρ;ext a b
  rw [substate,wire_symm,conjTranspose_conjTranspose,wire_right,wire_left];rfl

lemma coordinate_wire (f : ∀ i, A.dim i → B.dim i) :
    tensor (D:=B.dim) (E:=A.dim) (fun i => wire (f i)) =
      wire (fun x : Sys A => fun i => f i (x i)) := by
  ext y x
  simp only [tensor,of_apply,wire_apply,Fintype.prod_ite_zero,prod_const_one,← funext_iff]

variable {P : Layout L X} {Q : Layout L Y}
def LocalPermutation (P : Layout L X) (Q : Layout L Y) (e : X ≃ Y) :=
  ∀ i x y, P.account i x = P.account i y ↔ Q.account i (e x) = Q.account i (e y)

def move (P : Layout L X) (Q : Layout L Y) (e : X ≃ Y) : Sys P.R ≃ Sys Q.R :=
  P.place.symm.trans (e.trans Q.place)

lemma move_components [Nonempty X] {e : X ≃ Y} (h : LocalPermutation P Q e) :
    ∃ f : ∀ i,P.R.dim i → Q.R.dim i,
      (∀ i,Function.Injective (f i)) ∧ (fun x : Sys P.R => fun i => f i (x i)) = move P Q e := by
  let x₀ := P.place (Classical.arbitrary X)
  let g (i : L) (a : P.R.dim i) := Function.update x₀ i a
  let f (i : L) (a : P.R.dim i) := move P Q e (g i a) i
  have hs (i : L) (x y : Sys P.R) : x i = y i ↔ move P Q e x i = move P Q e y i := by
    simpa only [Layout.account,Equiv.apply_symm_apply,move,Equiv.trans_apply] using
      h i (P.place.symm x) (P.place.symm y)
  refine ⟨f,?_,?_⟩
  · intro i a b he
    have he' := (hs i (g i a) (g i b)).mpr he
    simpa [g] using he'
  funext x i
  apply (hs i (g i (x i)) x).mp
  simp [g]

theorem LocalPermutation.doIt [Nonempty X] {e : X ≃ Y} (h : LocalPermutation P Q e) :
    Performs P Q (relabel e.symm) := by
  obtain ⟨f,hf,e'⟩ := move_components h
  have hh := Dialogue.fixed (A:=P.R) (B:=Q.R) (fun i => wire (f i))
    (fun i => wire_unit (hf i))
  rw [coordinate_wire (A:=P.R) (B:=Q.R),e',wire_conj] at hh
  refine ⟨_,hh,fun ρ => ?_⟩
  ext a b
  simp [relabel,move]

lemma coincident [Nonempty X] {Q : Layout L X}
    (h : ∀ i x y, P.account i x = P.account i y ↔ Q.account i x = Q.account i y) :
    Performs P Q id := by
  have hp : LocalPermutation P Q (Equiv.refl X) := h
  exact hp.doIt

@[simp] lemma pair_agree (P : Layout L X) (Q : Layout L Y) (i : L) (x y : X × Y) :
    (P.pair Q).account i x = (P.pair Q).account i y ↔
      P.account i x.1 = P.account i y.1 ∧ Q.account i x.2 = Q.account i y.2 :=
  ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩

@[simp] lemma via_agree (P : Layout L X) (e : Y ≃ X) (i : L) (x y : Y) :
    (P.via e).account i x = (P.via e).account i y ↔
      P.account i (e x) = P.account i (e y) := Iff.rfl


end Marginal.Trees
end

/-! Any finite Kraus instrument in one lab is a primitive, not an
extra resource. The outcome can control the entire continuation. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]


def singleLab (i : L) (X : Type) [Fintype X] [DecidableEq X] : Layout L X where
  R := ⟨fun j => j=i → X⟩
  place :=
    { toFun := fun x _ _ => x
      invFun := fun x => x i rfl
      left_inv := fun _ => rfl
      right_inv := by
        intro x
        funext j h;subst j;rfl }

@[simp] lemma single_agree (i : L) (x y : X) (j : L) :
    (singleLab i X).account j x = (singleLab i X).account j y ↔ (j=i → x=y) :=
  ⟨fun e h => congrFun e h,fun h => funext fun e => h e⟩

def emptyLab {p : Prop} (h : ¬p) (X : Type) : Unique (p → X) where
  default := fun x => False.elim (h x)
  uniq _ := funext fun x => False.elim (h x)

def atLab (i : L) (F : Step X Y) (j : L) (t : j=i → F.B) :
    Matrix (j=i → Y) (j=i → X) ℂ :=
  if h : j=i then (F.K (t h)).submatrix (fun y => y h) (fun x => x h)
  else Matrix.of (fun _ _ => 1)

lemma atLab_tp (i : L) (F : Step X Y) (j : L) :
    ∑ t, (atLab i F j t)ᴴ * atLab i F j t = 1 := by
  by_cases h : j=i
  · subst j
    let eval (W : Type) : W ≃ (i=i → W) :=
      ⟨fun w _ => w,fun w => w rfl,fun _ => rfl,fun _ => rfl⟩
    rw [← Equiv.sum_comp (eval F.B)]
    simp only [atLab,dif_pos rfl]
    change (∑ t, ((F.K t).submatrix (eval Y).symm (eval X).symm)ᴴ *
      ((F.K t).submatrix (eval Y).symm (eval X).symm)) = _
    simp only [conjTranspose_submatrix,submatrix_mul_equiv]
    have e := congrArg (fun M : Op X => M.submatrix (eval X).symm (eval X).symm) F.tp
    rw [submatrix_one_equiv] at e
    ext x y
    simpa only [Matrix.sum_apply,submatrix_apply] using congrArg (fun m => m x y) e
  letI := emptyLab h X
  letI := emptyLab h Y
  letI := emptyLab h F.B
  ext x y
  simp [atLab,h,Matrix.mul_apply,Matrix.one_apply,Subsingleton.elim x y]

def Round.lab (i : L) (F : Step X Y) [DecidableEq F.B] :
    Round (singleLab i X).R (singleLab i Y).R where
  labels := (singleLab i F.B).R
  M := atLab i F
  tp := atLab_tp i F

lemma lab_branch (i : L) (F : Step X Y) [DecidableEq F.B] (b : F.B) :
    branchOf (Round.lab i F) ((singleLab i F.B).place b) =
      (F.K b).submatrix (singleLab i Y).place.symm (singleLab i X).place.symm := by
  ext x y
  change (∏ j, atLab i F j (fun _ => b) (x j) (y j)) = _
  rw [prod_eq_single i]
  · rw [atLab,dif_pos rfl];rfl
  · intro j _ h;rw [atLab,dif_neg h];rfl
  simp

lemma chart_substate (a : X ≃ U) (b : Y ≃ V) (K : Matrix Y X ℂ) (ρ : Op X) :
    substate (K.submatrix b.symm a.symm) (relabel a.symm ρ) =
      relabel b.symm (substate K ρ) := by
  simp only [relabel,substate,conjTranspose_submatrix,submatrix_mul_equiv]

lemma Performs.by_lab (i : L) (F : Step X Y) :
    Performs (singleLab i X) (singleLab i Y) F.run := by
  classical
  let R := Round.lab i F
  refine ⟨_,.send R (fun _ => id) (fun _ => .halt _),fun ρ => ?_⟩
  rw [announce,Step.run,action,relabel_sum]
  symm
  refine Fintype.sum_equiv (singleLab i F.B).place _ _ (fun b => ?_)
  dsimp only [id_eq,R]
  rw [lab_branch,chart_substate]


end Marginal.Trees
end

/-! Linearity and the elementary algebra of wiring. All transformations
remain valid with correlated, entangled spectators. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}


lemma Performs.scale {F : Op X → Op Y} (h : Performs P Q F)
    (c : ℂ) (ρ : Op X) : F (c • ρ) = c • F ρ := by
  have g := h.form.scale c (relabel P.place.symm ρ)
  have z := congrArg (relabel Q.place) g
  simp only [relabel_smul,relabel_cancel] at z
  exact z

lemma Performs.sum {F : Op X → Op Y} (h : Performs P Q F)
    {I : Type} [Fintype I] (f : I → Op X) : F (∑ i, f i) = ∑ i, F (f i) := by
  have g := h.form.sum (fun i => relabel P.place.symm (f i))
  have z := congrArg (relabel Q.place) g
  simp only [relabel_sum,relabel_cancel] at z
  exact z

lemma expand_tensor {F : Op X → Op Y} (h : Performs P Q F) (ρ : Op X) (σ : Op U) :
    expand U F (ρ ⊗ₖ σ) = (F ρ) ⊗ₖ σ := by
  ext ⟨x,y⟩ ⟨z,w⟩
  have he : (ρ ⊗ₖ σ).submatrix (fun i => (i,y)) (fun i => (i,w)) = σ y w • ρ := by
    ext i j;rw [submatrix_apply,kronecker_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]
  rw [expand,of_apply,he,h.scale,kronecker_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem Performs.switch (P : Layout L X) (Q : Layout L Y) [Nonempty X] [Nonempty Y] :
    Performs (P.pair Q) (Q.pair P) (relabel (Equiv.prodComm Y X)) := by
  have hs : LocalPermutation (P.pair Q) (Q.pair P) (Equiv.prodComm X Y) := by
    intro i x y
    simp only [pair_agree,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,and_comm]
  exact hs.doIt

theorem Performs.assoc (P : Layout L X) (Q : Layout L Y) (T : Layout L U)
    [Nonempty X] [Nonempty Y] [Nonempty U] :
    Performs (P.pair (Q.pair T)) ((P.pair Q).pair T) (relabel (Equiv.prodAssoc X Y U)) := by
  have hs : LocalPermutation (P.pair (Q.pair T)) ((P.pair Q).pair T)
      (Equiv.prodAssoc X Y U).symm := by
    intro i x y
    simp only [pair_agree,Equiv.prodAssoc_symm_apply,and_assoc]
  exact hs.doIt

def twist (X Y U : Type) : (X × Y) × U ≃ (X × U) × Y where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem Performs.rot (P : Layout L X) (Q : Layout L Y) (T : Layout L U)
    [Nonempty X] [Nonempty Y] [Nonempty U] :
    Performs ((P.pair Q).pair T) ((P.pair T).pair Q) (relabel (twist X U Y)) := by
  have hs : LocalPermutation ((P.pair Q).pair T) ((P.pair T).pair Q) (twist X Y U) := by
    intro i x y
    simp only [pair_agree,twist,Equiv.coe_fn_mk,and_assoc,and_left_comm,and_comm]
  exact hs.doIt

lemma switch_tensor (ρ : Op X) (σ : Op Y) :
    relabel (Equiv.prodComm Y X) (ρ ⊗ₖ σ) = σ ⊗ₖ ρ := by
  ext x y;rw [relabel,submatrix_apply,kronecker_apply,kronecker_apply,mul_comm];rfl

lemma assoc_tensor (ρ : Op X) (σ : Op Y) (μ : Op U) :
    relabel (Equiv.prodAssoc X Y U) (ρ ⊗ₖ (σ ⊗ₖ μ)) = (ρ ⊗ₖ σ) ⊗ₖ μ := by
  ext x y;simp [relabel,mul_assoc]

def second (X : Type) [Fintype X] [DecidableEq X] (F : Op Y → Op V)
    (ρ : Op (X × Y)) : Op (X × V) :=
  relabel (Equiv.prodComm X V) (expand X F (relabel (Equiv.prodComm Y X) ρ))

theorem Performs.pass {F : Op Y → Op V} (h : Performs Q J F)
    (P : Layout L X) [Nonempty X] [Nonempty Y] [Nonempty V] :
    Performs (P.pair Q) (P.pair J) (second X F) :=
  ((Performs.switch P Q).thenDo (h.carry P)).thenDo (Performs.switch J P)

lemma second_tensor {F : Op Y → Op V} (h : Performs Q J F) (ρ : Op X) (σ : Op Y) :
    second X F (ρ ⊗ₖ σ) = ρ ⊗ₖ F σ := by
  rw [second,switch_tensor,expand_tensor h,switch_tensor]


end Marginal.Trees
end

/-! Resource-consuming procedures with latent classical labels.
The same finite LOCC channel must implement the desired map on *each*
member of the ensemble; it never gets the label as a free input. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}
variable {Ω Γ : Type} {σ : Ω → Op U} {τ : Ω → Op V}
    {F : Ω → Op X → Op Y} {H : Ω → Op Y → Op W}


def Uses (T : Layout L U) (σ : Ω → Op U)
    (P : Layout L X) (Q : Layout L Y) (F : Ω → Op X → Op Y) :=
  ∃ G, Performs (P.pair T) Q G ∧ ∀ a ρ, G (ρ ⊗ₖ σ a) = F a ρ

lemma Uses.average [Fintype Ω] (h : Uses T σ P Q F) (p : Ω → ℝ) :
    ∃ G, Performs (P.pair T) Q G ∧ ∀ ρ,
      G (ρ ⊗ₖ (∑ i, p i • σ i)) = ∑ i, p i • F i ρ := by
  obtain ⟨G,g,e⟩ := h
  refine ⟨G,g,fun ρ => ?_⟩
  have he : ρ ⊗ₖ (∑ i, p i • σ i) = ∑ i, (p i:ℂ) • (ρ ⊗ₖ σ i) := by
    ext ⟨x,z⟩ ⟨y,w⟩
    simp only [kronecker_apply,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
      smul_eq_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro i _;ring
  rw [he,g.sum]
  apply sum_congr rfl
  intro i _
  rw [g.scale,e]
  ext x y;simp [Complex.real_smul]

lemma Uses.pull (h : Uses T σ P Q F) (f : Γ → Ω) :
    Uses T (σ ∘ f) P Q (F ∘ f) := by
  obtain ⟨G,g,e⟩ := h
  exact ⟨G,g,fun a => e (f a)⟩

lemma Uses.change (h : Uses T σ P Q F) {F' : Ω → Op X → Op Y} (h' : ∀ a, F a = F' a) :
    Uses T σ P Q F' := (funext h' : F=F') ▸ h

lemma Uses.after (h : Uses T σ P Q F) {J : Layout L W}
    {G : Op Y → Op W} (g : Performs Q J G) :
    Uses T σ P J (fun a => G ∘ F a) := by
  obtain ⟨U,u,e⟩ := h
  exact ⟨_,u.thenDo g,fun a ρ => by rw [Function.comp_apply,e];rfl⟩

lemma Uses.before (h : Uses T σ P Q F) {J : Layout L W}
    {G : Op W → Op X} (g : Performs J P G) :
    Uses T σ J Q (fun a => F a ∘ G) := by
  obtain ⟨U,u,e⟩ := h
  exact ⟨_,(g.carry T).thenDo u,fun a ρ => by rw [Function.comp_apply,expand_tensor g,e];rfl⟩

lemma Uses.pay [Nonempty X] [Nonempty V] [Nonempty U]
    {G : Op V → Op U} (h : Uses T σ P Q F) (g : Performs J T G)
    (e : ∀ a, G (τ a) = σ a) :
    Uses J τ P Q F := by
  obtain ⟨U,u,hu⟩ := h
  exact ⟨_,(g.pass P).thenDo u,fun a ρ => by
    rw [Function.comp_apply,second_tensor g,e,hu]⟩

theorem Uses.serial [Nonempty X] [Nonempty U] [Nonempty V] {K : Layout L W}
    (h : Uses T σ P Q F) (g : Uses J τ Q K H) :
    Uses (T.pair J) (fun a => (σ a) ⊗ₖ (τ a)) P K (fun a => H a ∘ F a) := by
  obtain ⟨A,ha,e⟩ := h
  obtain ⟨B,hb,f⟩ := g
  refine ⟨_,((Performs.assoc P T J).thenDo (ha.carry J)).thenDo hb,?_⟩
  intro a ρ
  simp only [Function.comp_apply,assoc_tensor,expand_tensor ha,e,f]

theorem Uses.ref [Nonempty X] [Nonempty U] [Nonempty V]
    (h : Uses T σ P Q F) (J : Layout L V) :
    Uses T σ (P.pair J) (Q.pair J) (fun a => expand V (F a)) := by
  obtain ⟨A,ha,e⟩ := h
  refine ⟨_,(Performs.rot P J T).thenDo (ha.carry J),?_⟩
  intro a ρ
  ext ⟨x,z⟩ ⟨y,w⟩
  have he : (relabel (twist X U V) (ρ ⊗ₖ σ a)).submatrix
        (fun i => (i,z)) (fun i => (i,w)) =
      (ρ.submatrix (fun i => (i,z)) (fun i => (i,w))) ⊗ₖ σ a := rfl
  rw [Function.comp_apply,expand,of_apply,he,e]
  rfl




end Marginal.Trees
end

/-! Disjoint resources can be ignored locally. No ability to project
onto an unobserved good branch is used or required. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}
variable {Ω Γ : Type} {σ : Ω → Op U} {τ : Ω → Op V}
    {F : Ω → Op X → Op Y} {H : Ω → Op Y → Op W}


def scalar (L : Type) : Layout L Unit where
  R := ⟨fun _ => Unit⟩
  place := ⟨fun _ _ => (),fun _ => (),fun _ => rfl,fun _ => rfl⟩

def clear (A : Regs L) : Round A (scalar L).R where
  labels := A
  M i x := Matrix.of (fun _ y => if y=x then 1 else 0)
  tp i := by
    ext x y
    change (∑ z, (Matrix.of (fun _ : Unit => fun t => if t=z then (1:ℂ) else 0))ᴴ *
        (Matrix.of (fun _ : Unit => fun t => if t=z then (1:ℂ) else 0))) x y =
      (1 : Op (A.dim i)) x y
    simp [Matrix.mul_apply,Matrix.sum_apply,Matrix.one_apply,ite_mul,mul_ite,eq_comm]

def forget (ρ : Op X) : Op Unit := Matrix.of fun _ _ => Matrix.trace ρ

lemma clear_value (ρ : Op (Sys A)) :
    announce (clear A) (fun _ => id) ρ = relabel (scalar L).place.symm (forget ρ) := by
  have h (x : Sys A) (y : Sys (scalar L).R) (z : Sys A) :
      branchOf (clear A) x y z = if z=x then 1 else 0 := by
    change (∏ i, if z i=x i then (1:ℂ) else 0) = _
    simp only [Fintype.prod_ite_zero,prod_const_one,← funext_iff]
  ext s t
  change (∑ x : Sys A, substate (branchOf (clear A) x) ρ) s t = Matrix.trace ρ
  simp [substate,Matrix.sum_apply,Matrix.mul_apply,h,Matrix.trace,ite_mul,mul_ite]

theorem Performs.clearIt (P : Layout L X) : Performs P (scalar L) forget := by
  refine ⟨_,.send (clear P.R) (fun _ => id) (fun _ => .halt _),fun ρ => ?_⟩
  rw [clear_value]
  apply congrArg (relabel (scalar L).place.symm)
  ext x y
  change Matrix.trace (relabel _ ρ) = Matrix.trace ρ
  simp only [relabel,Matrix.trace,diag_apply,submatrix_apply]
  exact Equiv.sum_comp P.place.symm (fun j => ρ j j)

lemma forget_state {ρ : Op X} (h : State ρ) : forget ρ = 1 := by
  ext x y;simp [forget,trace_re h,Matrix.one_apply]

theorem Performs.dropRight [Nonempty X] [Nonempty Y] (P : Layout L X) (Q : Layout L Y) :
    ∃ G, Performs (P.pair Q) P G ∧ ∀ ρ σ, State σ → G (ρ ⊗ₖ σ) = ρ := by
  let e : X × Unit ≃ X := ⟨Prod.fst,fun x => (x,()),fun _ => rfl,fun _ => rfl⟩
  have h : LocalPermutation (P.pair (scalar L)) P e := by
    intro i x y
    rw [pair_agree]
    exact and_iff_left (show (scalar L).account i x.2 = (scalar L).account i y.2 from rfl)
  refine ⟨_,((Performs.clearIt Q).pass P).thenDo h.doIt,?_⟩
  intro ρ σ hσ
  rw [Function.comp_apply,second_tensor (Performs.clearIt Q),forget_state hσ]
  ext x y;change ρ x y * ((1:Op Unit) () ()) = _
  simp

lemma Performs.provided [Nonempty X] [Nonempty U]
    {φ : Op X → Op Y} (h : Performs P Q φ) (hs : ∀ i, State (σ i)) :
    Uses T σ P Q (fun _ => φ) := by
  obtain ⟨G,g,e⟩ := Performs.dropRight P T
  exact ⟨_,g.thenDo h,fun i ρ => by rw [Function.comp_apply,e ρ _ (hs i)]⟩

theorem Uses.ignore [Nonempty X] [Nonempty U] [Nonempty V]
    (h : Uses T σ P Q F) (ht : ∀ a, State (τ a)) (J : Layout L V) :
    Uses (T.pair J) (fun a => σ a ⊗ₖ τ a) P Q F := by
  obtain ⟨G,g,e⟩ := Performs.dropRight T J
  exact h.pay g (fun a => e _ _ (ht a))


end Marginal.Trees
end

/-! Independent execution and packing by an arbitrary finite index
set, including the empty index set. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {I : Type} [Fintype I] [DecidableEq I]
    {X Y U : I → Type}
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]
    [∀ i,Fintype (Y i)] [∀ i,DecidableEq (Y i)] [∀ i,Nonempty (Y i)]
    [∀ i,Fintype (U i)] [∀ i,DecidableEq (U i)] [∀ i,Nonempty (U i)]


def many (P : ∀ i, Layout L (X i)) : Layout L (Product X) where
  R := ⟨fun l => ∀ i,(P i).R.dim l⟩
  place :=
    { toFun := fun x l i => (P i).place (x i) l
      invFun := fun y i => (P i).place.symm (fun l => y l i)
      left_inv := by intro x;funext i;exact Equiv.symm_apply_apply (P i).place (x i)
      right_inv := by intro x;funext l i;exact congrFun ((P i).place.apply_symm_apply (fun l => x l i)) l }

@[simp] lemma many_agree (P : ∀ i, Layout L (X i)) (l : L) (x y : Product X) :
    (many P).account l x = (many P).account l y ↔
    ∀ i, (P i).account l (x i) = (P i).account l (y i) :=
  ⟨fun h => congrFun h,fun h => funext h⟩

abbrev Other (i : I) := {j // j ≠ i}

lemma peel (P : ∀ i, Layout L (X i)) (i : I) :
    LocalPermutation (many P)
      ((P i).pair (many (X:=fun j : Other i => X j.val) (fun j => P j.val)))
      (Equiv.piSplitAt i X) := by
  intro l x y
  rw [many_agree,pair_agree,many_agree]
  constructor
  · exact fun h => ⟨h i,fun j => h j.val⟩
  rintro ⟨h,q⟩ j
  by_cases e : j=i
  · subst j;exact h
  exact q ⟨j,e⟩

lemma peel_tensor (i : I) (ρ : ∀ i,Op (X i)) :
    relabel (Equiv.piSplitAt i X).symm (tensor ρ) =
      (ρ i) ⊗ₖ (tensor (D:=fun j : Other i => X j.val) (fun j => ρ j.val)) := by
  have he : tensor ρ = relabel (Equiv.piSplitAt i X)
      ((ρ i) ⊗ₖ (tensor (D:=fun j : Other i => X j.val) (fun j => ρ j.val))) := by
    ext x y
    exact Fintype.prod_eq_mul_prod_subtype_ne (fun j => ρ j (x j) (y j)) i
  rw [he,relabel_cancel']

lemma LocalPermutation.back {X Y : Type} {P : Layout L X} {Q : Layout L Y}
    {e : X ≃ Y} (h : LocalPermutation P Q e) : LocalPermutation Q P e.symm := by
  intro l x y
  simpa using (h l (e.symm x) (e.symm y)).symm

lemma other_card (i : I) : Fintype.card (Other i) < Fintype.card I := by
  apply Fintype.card_lt_of_injective_not_surjective (fun j : Other i => j.val) Subtype.val_injective
  intro h
  obtain ⟨j,hj⟩ := h i
  exact j.property hj

theorem many_run (P : ∀ i, Layout L (X i)) (Q : ∀ i, Layout L (Y i))
    (F : ∀ i, Op (X i) → Op (Y i)) (h : ∀ i, Performs (P i) (Q i) (F i)) :
    ∃ G, Performs (many P) (many Q) G ∧
      ∀ ρ : ∀ i,Op (X i), G (tensor ρ) = tensor (fun i => F i (ρ i)) := by
  classical
  generalize he : Fintype.card I = n
  induction n using Nat.strong_induction_on generalizing I X Y with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl hI =>
      let e : Product X ≃ Product Y :=
        ⟨fun _ i => isEmptyElim i,fun _ i => isEmptyElim i,
        fun _ => Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩
      have hp : LocalPermutation (many P) (many Q) e := by
        intro l x y
        rw [Subsingleton.elim x y];exact iff_of_true rfl rfl
      refine ⟨_,hp.doIt,fun ρ => ?_⟩
      ext a b;simp [relabel,tensor]
    | inr hI =>
      let i := hI.some
      obtain ⟨G,g,e⟩ := ih (Fintype.card (Other i)) (he ▸ other_card i)
        (I:=Other i) (X:=fun j => X j.val) (Y:=fun j => Y j.val)
        (fun j => P j.val) (fun j => Q j.val) (fun j => F j.val)
        (fun j => h j.val) rfl
      have u := ((peel P i).doIt.thenDo ((h i).carry
        (many (X:=fun j : Other i => X j.val) (fun j => P j.val)))).thenDo (g.pass (Q i))
      refine ⟨_,u.thenDo (peel Q i).back.doIt,fun ρ => ?_⟩
      simp only [Function.comp_apply]
      rw [peel_tensor,expand_tensor (h i),second_tensor g,e]
      have he' := peel_tensor i (fun j => F j (ρ j))
      rw [← he',Equiv.symm_symm,relabel_cancel]


end Marginal.Trees
end

/-! Product decompositions suffice to identify the assembled channel
on arbitrary input operators, not just independent systems. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {I : Type} [Fintype I] [DecidableEq I]
    {X Y U : I → Type}
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]
    [∀ i,Fintype (Y i)] [∀ i,DecidableEq (Y i)] [∀ i,Nonempty (Y i)]
    [∀ i,Fintype (U i)] [∀ i,DecidableEq (U i)] [∀ i,Nonempty (U i)]


def braid (X Y : I → Type) : Product X × Product Y ≃ Product (fun i => X i × Y i) where
  toFun x i := (x.1 i,x.2 i)
  invFun x := (fun i => (x i).1,fun i => (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma braid_local (P : ∀ i,Layout L (X i)) (Q : ∀ i, Layout L (Y i)) :
    LocalPermutation ((many P).pair (many Q))
      (many (X:=fun i => X i × Y i) (fun i => (P i).pair (Q i))) (braid X Y) := by
  intro j x y
  simp only [pair_agree,many_agree,forall_and];rfl

lemma braid_tensor (ρ : ∀ i, Op (X i)) (σ : ∀ i, Op (Y i)) :
    relabel (braid X Y).symm (tensor ρ ⊗ₖ tensor σ) =
      tensor (D:=fun i => X i × Y i) (E:=fun i => X i × Y i)
        (fun i => ρ i ⊗ₖ σ i) := by
  ext x y
  exact (Finset.prod_mul_distrib (s:=univ) (f:=fun i => ρ i (x i).1 (y i).1) (g:=fun i => σ i (x i).2 (y i).2)).symm

lemma pin_right {P : Layout L (Product X)} {Q : Layout L (Product X)} {V : Type}
    [Fintype V] [DecidableEq V] {T : Layout L V}
    {G : Op (Product X × V) → Op (Product X)}
    {σ : Op V} {K : ∀ i, Ops (X i)}
    (h : Performs (P.pair T) Q G)
    (h₀ : ∀ μ : ∀ i, Op (X i),
     G (tensor μ ⊗ₖ σ) = tensor (fun i => (K i).run (μ i))) :
    ∀ ρ, G (ρ ⊗ₖ σ) = (parallel K).run ρ := by
  intro ρ
  have e {J : Type} [Fintype J] (f : J → Op (Product X)) :
      (∑ i, f i) ⊗ₖ σ = ∑ i, f i ⊗ₖ σ := by
    ext ⟨x,z⟩ ⟨y,w⟩;simp only [Matrix.sum_apply,kronecker_apply,Finset.sum_mul]
  rw [matrix_eq_sum_single ρ,e,h.sum,run_sum]
  apply sum_congr rfl;intro x _
  rw [e,h.sum,run_sum]
  apply sum_congr rfl;intro y _
  rw [show Matrix.single x y (ρ x y) = ρ x y • Matrix.single x y (1:ℂ)
        by simp,smul_kronecker,h.scale,run_smul,tensor_entry,h₀,parallel_product]

theorem Uses.parallel {Ω : Type} (P Q : ∀ i,Layout L (X i))
    (T : ∀ i,Layout L (Y i)) (σ : Ω → ∀ i,Op (Y i)) (K : Ω → ∀ i,Ops (X i))
    (h : ∀ i, Uses (T i) (fun a => σ a i) (P i) (Q i) (fun a => (K a i).run)) :
    Uses (many T) (fun a => tensor (σ a)) (many P) (many Q)
      (fun a => (Seed.parallel (K a)).run) := by
  choose G g e using h
  obtain ⟨H,q,f⟩ := many_run (X:=fun i => X i × Y i) (fun i => (P i).pair (T i)) Q G g
  have ht := (braid_local P T).doIt.thenDo q
  refine ⟨_,ht,fun a => pin_right ht ?_⟩
  intro μ
  rw [Function.comp_apply,braid_tensor,f]
  simp_rw [e]


end Marginal.Trees
end

/-! Continuing after a public readout from one laboratory. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}


lemma lab_carry (i : L) (F : Step X Y) [DecidableEq F.B] (T : Layout L U) (b : F.B) :
    branchOf ((Round.lab i F).carry T.R) ((singleLab i F.B).place b) =
      (F.K b ⊗ₖ (1:Op U)).submatrix ((singleLab i Y).pair T).place.symm
        ((singleLab i X).pair T).place.symm := by
  ext a d
  obtain ⟨⟨x,z⟩,rfl⟩ := (unpair (singleLab i Y).R T.R).symm.surjective a
  obtain ⟨⟨y,w⟩,rfl⟩ := (unpair (singleLab i X).R T.R).symm.surjective d
  erw [carry_apply (Z:=T.R) (Round.lab i F) ((singleLab i F.B).place b) x z y w,lab_branch,submatrix_apply,submatrix_apply]
  change _ = (F.K b ⊗ₖ (1:Op U))
    ((singleLab i Y).place.symm x,T.place.symm z)
    ((singleLab i X).place.symm y,T.place.symm w)
  simp only [kronecker_apply,Matrix.one_apply,T.place.symm.injective.eq_iff]
  split <;> simp

def cascade (F : Step X Y) (C : F.B → Op (Y × U) → Op V) :
    Op (X × U) → Op V :=
  fun ρ => ∑ b, C b (substate (F.K b ⊗ₖ (1 : Op U)) ρ)

theorem Performs.adaptive (i : L) (F : Step X Y) (T : Layout L U)
    (C : F.B → Op (Y × U) → Op V)
    (h : ∀ b, Performs ((singleLab i Y).pair T) J (C b)) :
    Performs ((singleLab i X).pair T) J (cascade F C) := by
  classical
  choose G g e using h
  let R := (Round.lab i F).carry T.R
  let pick := (singleLab i F.B).place
  let D := G ∘ pick.symm
  refine ⟨_,.send R D (fun a => g _),fun ρ => ?_⟩
  unfold announce cascade
  rw [relabel_sum]
  symm
  refine Fintype.sum_equiv pick _ _ (fun b => ?_)
  symm
  rw [show D (pick b) = G b by simp [D]]
  dsimp only [R,pick]
  rw [lab_carry]
  exact (congrArg (G b) (chart_substate ((singleLab i X).pair T).place
    ((singleLab i Y).pair T).place (F.K b ⊗ₖ (1:Op U)) ρ)).trans (e b _)

def coin (I : Type) [Fintype I] [Nonempty I] : Step Unit Unit where
  B := I
  K _ := factor I • 1
  tp := by
    have h : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp only [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,conjTranspose_one,Matrix.one_mul,
      smul_smul,factor_sq,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ]
    rw [mul_comm (factor I) _,factor_sq,mul_inv_cancel₀ h,one_smul]

def fstUnitor (X : Type) : Unit × X ≃ X :=
  ⟨Prod.snd,fun x => ((),x),fun _ => rfl,fun _ => rfl⟩

lemma unitor_local (i : L) (P : Layout L X) :
    LocalPermutation ((singleLab i Unit).pair P) P (fstUnitor X) := by
  intro j x y
  rw [pair_agree,single_agree]
  exact and_iff_right (fun _ => Subsingleton.elim _ _)

variable {I : Type} [Fintype I] [Nonempty I]

lemma coin_branch (ρ : Op X) (i : I) :
    relabel (fstUnitor X).symm (substate ((coin I).K i ⊗ₖ (1:Op X)) (relabel (fstUnitor X) ρ))
      = (Fintype.card I:ℂ)⁻¹ • ρ := by
  change relabel _ (substate ((factor I • (1:Op Unit)) ⊗ₖ _) _) = _
  rw [smul_kronecker,one_kronecker_one,substate,conjTranspose_smul,conjTranspose_one,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,
    factor_sq,relabel_smul,relabel_cancel']

theorem Performs.mix (i : L) [Nonempty X] (F : I → Op X → Op Y)
    (h : ∀ a, Performs P Q (F a)) :
    Performs P Q (fun ρ => (Fintype.card I:ℂ)⁻¹ • ∑ a, F a ρ) := by
  have u := unitor_local i P
  let G : I → Op (Unit × X) → Op Y := fun a => F a ∘ relabel (fstUnitor X).symm
  have hm := u.back.doIt.thenDo
    (Performs.adaptive i (coin I) P (J:=Q) G (fun a => u.doIt.thenDo (h a)))
  have he : cascade (coin I) G ∘ relabel (fstUnitor X) =
      fun ρ => (Fintype.card I:ℂ)⁻¹ • ∑ a, F a ρ := by
    funext ρ
    unfold cascade
    rw [Function.comp_apply,Finset.smul_sum]
    apply sum_congr rfl
    intro a _
    change F a (relabel (fstUnitor X).symm _) = _
    exact (congrArg (F a) (coin_branch (I:=I) ρ a)).trans ((h a).scale _ _)
  exact he ▸ hm



end Marginal.Trees
end

/-! Entire Bell-basis measurement and receiver instrument. The
effective Kraus operators are exactly the previously checked transfers. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

open Marginal.Hash
variable {I : Type} [Fintype I] [DecidableEq I]


def adjoinVec (X : Type) [DecidableEq X] (ψ : Y → ℂ) : Matrix (X × Y) X ℂ :=
  Matrix.of fun a x => if a.1=x then ψ a.2 else 0

lemma adjoin_density (ρ : Op X) (ψ : Y → ℂ) :
    ρ ⊗ₖ Seed.pure ψ = substate (adjoinVec X ψ) ρ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [adjoinVec,substate,Matrix.mul_apply,Seed.pure,ite_mul,mul_ite,apply_ite (starRingEnd ℂ)];ring

lemma adjoin_eval (K : Matrix U (X × Y) ℂ) (ψ : Y → ℂ) (r : U) (x : X) :
    (K * adjoinVec X ψ) r x = ∑ b, K r (x,b) * ψ b := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single x]
  · simp [adjoinVec]
  · intro a _ ha;simp [adjoinVec,ha]
  simp

lemma substate_mul (A : Matrix U Y ℂ) (B : Matrix Y X ℂ) (ρ : Op X) :
    substate A (substate B ρ) = substate (A * B) ρ := by
  simp only [substate,conjTranspose_mul,Matrix.mul_assoc]

def normKet (x y : Word I) (p : Pair I) := Wire.factor (Word I) * ket x y p.1 p.2

lemma factor_self (X : Type) [Fintype X] :
    star (Wire.factor X) = Wire.factor X := by simp [Wire.factor,Complex.star_def]

lemma normKet_state (x y : Word I) : density x y = Seed.pure (normKet x y) := by
  ext a b
  rw [density,Seed.pure,of_apply,of_apply,projector,outer,normKet,normKet,star_mul]
  rw [div_eq_mul_inv,← factor_sq]
  ring

def bellRead (I : Type) [Fintype I] [DecidableEq I] : Step (Pair I) Unit where
  B := Pair I
  K b := Matrix.of (fun _ => normKet b.1 b.2)
  tp := by
    ext ⟨x,y⟩ ⟨a,b⟩
    rw [Matrix.sum_apply,Fintype.sum_prod_type]
    simp only [Matrix.mul_apply,Fintype.sum_unique,conjTranspose_apply,of_apply,
      normKet,star_mul,ket_star,Matrix.one_apply,Prod.mk.injEq]
    have hh (s t : ℂ) : (s * star (Wire.factor (Word I))) * (Wire.factor (Word I) * t) =
        (Fintype.card (Word I):ℂ)⁻¹ * (s*t) := by rw [← factor_sq];ring
    simp only [hh,← Finset.mul_sum,bell_complete]
    have hz : (Fintype.card (Word I):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    split <;> simp [hz]

def receiver (e : Pair I) : Matrix (Word I) (Unit × Word I) ℂ :=
  (pauli e.1 e.2)ᴴ * wire (fstUnitor (Word I))

lemma receiver_do (i j : L) (e : Pair I) :
    Performs ((singleLab i Unit).pair (singleLab j (Word I)))
      (singleLab j (Word I)) (substate (receiver e)) := by
  have ht : ((pauli e.1 e.2)ᴴ)ᴴ * (pauli e.1 e.2)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose,mul_eq_one_comm];exact pauli_unit _ _
  have h := (unitor_local i (singleLab j (Word I))).doIt.thenDo
    (Performs.by_lab j (single _ ht))
  have he : (single _ ht).run ∘ relabel (fstUnitor (Word I)).symm =
      substate (receiver e) := by
    funext ρ;rw [Function.comp_apply,single_run,← wire_conj,substate_mul];rfl
  exact he ▸ h

lemma receiver_entry (u v r a : Word I) :
    receiver (u,v) r ((),a) = if a=r+u then sign (r ⬝ᵥ v) else 0 := by
  rw [receiver,wire_right,conjTranspose_apply,pauli,of_apply,ket_star]
  rfl

lemma bell_joint (u v r i j k : Word I) :
    (receiver (u,v) * ((bellRead I).K (u,v) ⊗ₖ (1:Op (Word I)))) r ((i,j),k) =
      (if k=r+u then sign (r ⬝ᵥ v) else 0) * normKet u v (i,j) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_unique]
  simp only [receiver_entry,kronecker_apply,Matrix.one_apply]
  simp [mul_ite,ite_mul,bellRead]
  erw [receiver_entry]
  simp [ite_mul]

theorem bilateral_transfer (x y u v : Word I) :
    ((receiver (u,v) * ((bellRead I).K (u,v) ⊗ₖ (1:Op (Word I)))) *
      wire (Equiv.prodAssoc (Word I) (Word I) (Word I)).symm) *
       adjoinVec (Word I) (normKet x y) = transfer x y u v := by
  ext r a
  rw [adjoin_eval,Fintype.sum_prod_type]
  simp only [wire_right,Equiv.prodAssoc_symm_apply,bell_joint,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true,transfer,of_apply]
  rw [Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl;intro b _
  rw [normKet,normKet,div_eq_mul_inv,← factor_sq,factor_self]
  ring


end Marginal.Trees
end

/-! Teleportation on an arbitrary Bell-word ensemble with unknown
labels, with both parties' actions in the physical tree language. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

open Marginal.Hash
variable {I : Type} [Fintype I] [DecidableEq I]


def ends (i j : L) (I : Type) [Fintype I] [DecidableEq I] : Layout L (Pair I) :=
  (singleLab i (Word I)).pair (singleLab j (Word I))

def duplex (i j : L) : Layout L Two :=
  (singleLab i Bool).pair (singleLab j Bool)

lemma positions_local (i j : L) (I : Type) [Fintype I] [DecidableEq I] :
    LocalPermutation (ends i j I)
      (many (X:=fun _ : I => Two) (fun _ => duplex i j)) (positions I) := by
  intro l a b
  simp only [ends,duplex,many_agree,pair_agree,single_agree]
  constructor
  · rintro ⟨hi,hj⟩ t
    change (l=i → unbit (a.1 t) = unbit (b.1 t)) ∧ (l=j → unbit (a.2 t) = unbit (b.2 t))
    exact ⟨fun h => congrArg unbit (congrFun (hi h) t),fun h => congrArg unbit (congrFun (hj h) t)⟩
  intro h
  constructor
  · intro e;funext t
    have hg : unbit (a.1 t) = unbit (b.1 t) := (h t).1 e
    simpa using congrArg bit hg
  intro e;funext t
  have hg : unbit (a.2 t) = unbit (b.2 t) := (h t).2 e
  simpa using congrArg bit hg

lemma lab_pair (i : L) (X Y : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Nonempty X] [Nonempty Y] :
    Performs ((singleLab i X).pair (singleLab i Y)) (singleLab i (X × Y)) id := by
  apply coincident
  intro j x y
  simp only [pair_agree,single_agree,Prod.ext_iff,forall_and]

def correctedHop (I : Type) [Fintype I] [DecidableEq I] :
    Op (Word I × Pair I) → Op (Word I) :=
  cascade (bellRead I) (fun e => substate (receiver e)) ∘
    relabel (Equiv.prodAssoc (Word I) (Word I) (Word I))

lemma corrected_performs (i j : L) (I : Type) [Fintype I] [DecidableEq I] :
    Performs ((singleLab i (Word I)).pair (ends i j I)) (singleLab j (Word I))
      (correctedHop I) := by
  let P := singleLab i (Word I)
  let Q := singleLab j (Word I)
  have h := (Performs.assoc P P Q).thenDo ((lab_pair i (Word I) (Word I)).carry Q)
  have x : expand (Word I) (id : Op (Pair I) → Op (Pair I)) = id := rfl
  rw [x,Function.id_comp] at h
  exact h.thenDo (Performs.adaptive i (bellRead I) Q
    (fun e => substate (receiver e)) (fun e => receiver_do i j e))

theorem corrected_effect (x y : Word I) (ρ : Op (Word I)) :
    correctedHop I (ρ ⊗ₖ density x y) = substate (pauli x y) ρ := by
  rw [correctedHop,Function.comp_apply,normKet_state,adjoin_density]
  have hw : relabel (Equiv.prodAssoc (Word I) (Word I) (Word I)) =
      substate (wire (Equiv.prodAssoc (Word I) (Word I) (Word I)).symm) :=
    (wire_conj (Equiv.prodAssoc (Word I) (Word I) (Word I)).symm).symm
  rw [hw]
  unfold cascade
  change (∑ b : Pair I, _) = _
  rw [Fintype.sum_prod_type]
  have h (u v : Word I) :
      substate (receiver (u,v)) (substate ((bellRead I).K (u,v) ⊗ₖ (1:Op (Word I)))
        (substate (wire (Equiv.prodAssoc (Word I) (Word I) (Word I)).symm)
          (substate (adjoinVec (Word I) (normKet x y)) ρ))) =
      substate (transfer x y u v) ρ := by
    rw [substate_mul,substate_mul,substate_mul,bilateral_transfer]
  simp_rw [h]
  exact byproduct x y ρ

theorem hop_with_bank {Ω : Type} (i j : L) (a : Ω → I → Label) :
    Uses (many (X:=fun _ : I => Two) (fun _ => duplex i j))
      (fun ω => tensor (D:=fun _ : I => Two) (fun t => phi (a ω t)))
      (singleLab i (Word I)) (singleLab j (Word I)) (fun ω => (hop (a ω)).run) := by
  let σ (ω : Ω) := density (Prod.fst ∘ a ω) (Prod.snd ∘ a ω)
  have h : Uses (ends i j I) σ (singleLab i (Word I)) (singleLab j (Word I))
      (fun ω => (hop (a ω)).run) := by
    refine ⟨_,corrected_performs i j I,fun ω ρ => ?_⟩
    exact (corrected_effect (Prod.fst ∘ a ω) (Prod.snd ∘ a ω) ρ).trans
      (single_run _ (pauli_unit _ _) ρ).symm
  apply h.pay (positions_local i j I).back.doIt
  intro ω
  ext x y
  exact tensor_phi (a ω) x y


end Marginal.Trees
end

/-! Unobserved product ensembles of marked Bell pairs. A subroutine
may consume only its own injectively identified share. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

open Marginal.Hash
variable {Ω : Type}
variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U}
variable {F : Ω → Op X → Op Y} {G : Ω → Op Y → Op U}


structure Pool (L Ω : Type) where
  Slot : Type
  [fin : Fintype Slot]
  [dec : DecidableEq Slot]
  ends : Slot → L × L
  label : Ω → Slot → Label

attribute [instance] Pool.fin Pool.dec

namespace Pool
variable (M N : Pool L Ω)
abbrev Bulk := M.Slot → Two

def layout : Layout L M.Bulk :=
  many (X:=fun _ : M.Slot => Two) (fun i => duplex (M.ends i).1 (M.ends i).2)

def branch (a : Ω) : Op M.Bulk :=
  tensor (D:=fun _ : M.Slot => Two) (fun i => phi (M.label a i))

lemma phi_trace (l : Label) : prob (phi l) 1 = 1 := by
  have q : ∀ n : Marginal.Hash.B, n=0 ∨ n=1 := by decide
  obtain ⟨x,y⟩ := l
  rw [p_identity]
  have h : Matrix.trace (phi (x,y)) = 1 := by
    rcases q x with rfl|rfl <;> rcases q y with rfl|rfl <;>
      simp [Matrix.trace,Fintype.sum_prod_type,phi_apply,Hash.vec,parity,bit,sign,bit_double] <;> ring
  rw [h];rfl

lemma branch_ok (a : Ω) : State (M.branch a) :=
  tensor_state _ (fun _ => ⟨phi_psd _,phi_trace _⟩)

def append : Pool L Ω where
  Slot := M.Slot ⊕ N.Slot
  ends := Sum.elim M.ends N.ends
  label a := Sum.elim (M.label a) (N.label a)

abbrev split := Equiv.sumArrowEquivProdArrow M.Slot N.Slot Two

lemma split_local : LocalPermutation (M.append N).layout (M.layout.pair N.layout) (M.split N) := by
  intro i x y
  rw [pair_agree,layout,layout,layout,many_agree,many_agree,many_agree]
  exact ⟨fun h => ⟨fun j => h (.inl j),fun j => h (.inr j)⟩,
    fun h j => by cases j with
    | inl j => exact h.1 j
    | inr j => exact h.2 j⟩

lemma split_branch (a : Ω) : relabel (M.split N).symm ((M.append N).branch a) =
    M.branch a ⊗ₖ N.branch a := by
  ext ⟨x,y⟩ ⟨z,w⟩
  exact Fintype.prod_sum_type (fun t : M.Slot ⊕ N.Slot => phi ((M.append N).label a t)
    ((M.split N).symm (x,y) t) ((M.split N).symm (z,w) t))

lemma subpool (f : M.Slot → N.Slot) (hf : Function.Injective f)
    (e : ∀ j, N.ends (f j) = M.ends j) (q : ∀ a j,N.label a (f j) = M.label a j) :
    ∃ G, Performs N.layout M.layout G ∧ ∀ a,G (N.branch a)=M.branch a := by
  classical
  let R : Set N.Slot := Set.range f
  letI : DecidablePred R := fun j => Classical.propDecidable (R j)
  let D : Pool L Ω :=
    ⟨(Rᶜ : Set N.Slot),fun i => N.ends i.val,fun a i => N.label a i.val⟩
  let E : (M.append D).Slot ≃ N.Slot :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.sumCompl R)
  have he (j : (M.append D).Slot) : N.ends (E j) = (M.append D).ends j := by
    cases j with
    | inl j => exact e j
    | inr j => rfl
  have hq (a : Ω) (j : (M.append D).Slot) : N.label a (E j) = (M.append D).label a j := by
    cases j with
    | inl j => exact q a j
    | inr j => rfl
  let b := Equiv.arrowCongr E.symm (Equiv.refl Two)
  have hb : LocalPermutation N.layout (M.append D).layout b := by
    intro l x y
    rw [layout,layout,many_agree,many_agree]
    change (∀ j, (duplex (N.ends j).1 (N.ends j).2).account l (x j) =
        (duplex (N.ends j).1 (N.ends j).2).account l (y j)) ↔
      ∀ j, (duplex ((M.append D).ends j).1 ((M.append D).ends j).2).account l (x (E j)) =
        (duplex ((M.append D).ends j).1 ((M.append D).ends j).2).account l (y (E j))
    let test (j : N.Slot) (b : L × L) := (duplex b.1 b.2).account l (x j) = (duplex b.1 b.2).account l (y j)
    change (∀ j, test j (N.ends j)) ↔ ∀ j, test (E j) ((M.append D).ends j)
    constructor
    · intro h j; rw [← he];exact h _
    intro h j
    obtain ⟨j,rfl⟩ := E.surjective j
    rw [he]; exact h j
  have hh (a : Ω) : relabel b.symm (N.branch a) = (M.append D).branch a := by
    ext x y
    rw [relabel,submatrix_apply,branch,branch,tensor,tensor,of_apply,of_apply,← Equiv.prod_comp E]
    apply prod_congr rfl
    intro j _
    change phi (N.label a (E j)) (x (E.symm (E j))) (y (E.symm (E j))) = _
    rw [hq,Equiv.symm_apply_apply]
  obtain ⟨d,g,t⟩ := Performs.dropRight M.layout D.layout
  refine ⟨_,(hb.doIt.thenDo (M.split_local D).doIt).thenDo g,fun a => ?_⟩
  exact (congrArg (d ∘ relabel (M.split D).symm) (hh a)).trans
    ((congrArg d (M.split_branch D a)).trans (t _ _ (D.branch_ok a)))

end Pool

abbrev Paid (M : Pool L Ω) (P : Layout L X) (Q : Layout L Y) (F : Ω → Op X → Op Y) :=
  Uses M.layout M.branch P Q F

variable [Nonempty X] {M N : Pool L Ω}

lemma pay_subset (h : Paid M P Q F)
    (f : M.Slot → N.Slot) (hf : Function.Injective f)
    (e : ∀ j, N.ends (f j) = M.ends j) (q : ∀ a j,N.label a (f j) = M.label a j) :
    Paid N P Q F := by
  obtain ⟨d,g,t⟩ := M.subpool N f hf e q
  exact h.pay g t

lemma pay_both (h : Paid M P Q F) (g : Paid N Q T G) :
    Paid (M.append N) P T (fun a => G a ∘ F a) :=
  (h.serial g).pay (M.split_local N).doIt (M.split_branch N)



end Marginal.Trees
end

/-! Serial and simultaneous subprotocols pay with disjoint subpools
of the same initial stock. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

open Marginal.Hash
variable {Ω : Type}
variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U}
variable {F : Ω → Op X → Op Y} {G : Ω → Op Y → Op U}

variable {M N R : Pool L Ω}

lemma pay_consecutive [Nonempty X] (h : Paid M P Q F) (g : Paid N Q T G)
    (f : M.Slot → R.Slot) (ff : Function.Injective f)
    (e : ∀ j, R.ends (f j) = M.ends j) (q : ∀ a j,R.label a (f j) = M.label a j)
    (k : N.Slot → R.Slot) (kk : Function.Injective k)
    (e' : ∀ j, R.ends (k j) = N.ends j) (q' : ∀ a j,R.label a (k j) = N.label a j)
    (apart : ∀ i j, f i ≠ k j) :
    Paid R P T (fun a => G a ∘ F a) := by
  apply pay_subset (pay_both h g) (Sum.elim f k)
  · intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (ff h)
      | inr j => exact False.elim (apart i j h)
    | inr i =>
      cases j with
      | inl j => exact False.elim (apart j i h.symm)
      | inr j => exact congrArg Sum.inr (kk h)
  · rintro (i|i);exact e i;exact e' i
  · rintro a (i|i);exact q a i;exact q' a i

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Pool
variable (M : I → Pool L Ω)

def pile : Pool L Ω where
  Slot := Σ i,(M i).Slot
  ends t := (M t.1).ends t.2
  label a t := (M t.1).label a t.2

def unpack : (pile M).Bulk ≃ (∀ i,(M i).Bulk) :=
  Equiv.piCurry (β:=fun i => (M i).Slot) (fun _ _ => Two)

lemma unpack_local : LocalPermutation (pile M).layout
    (many (X:=fun i => (M i).Bulk) (fun i => (M i).layout)) (unpack M) := by
  intro j x y
  rw [many_agree]
  simp only [layout,many_agree]
  exact ⟨fun h i t => h ⟨i,t⟩,fun h u => h u.1 u.2⟩

lemma unpack_value (a : Ω) : relabel (unpack M).symm ((pile M).branch a) =
    tensor (D:=fun i => (M i).Bulk) (fun i => (M i).branch a) := by
  ext x y
  exact Fintype.prod_sigma (fun t : Σ i,(M i).Slot => phi ((M t.1).label a t.2) (x t.1 t.2) (y t.1 t.2))

end Pool

variable {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]

theorem pay_parallel (M : I → Pool L Ω)
    (P Q : ∀ i,Layout L (D i)) (K : Ω → ∀ i,Ops (D i))
    (h : ∀ i, Paid (M i) (P i) (Q i) (fun a => (K a i).run)) :
    Paid (Pool.pile M) (many P) (many Q) (fun a => (Seed.parallel (K a)).run) := by
  have hp := Uses.parallel P Q (Y:=fun i => (M i).Bulk) (fun i => (M i).layout)
    (fun a i => (M i).branch a) K h
  exact hp.pay (Pool.unpack_local M).doIt (Pool.unpack_value M)

theorem pay_draw [Nonempty X] [Nonempty I] (i : L) (M : Pool L Ω)
    (K : Ω → I → Step X X)
    (P Q : Layout L X) (h : ∀ j, Paid M P Q (fun a => (K a j).run)) :
    Paid M P Q (fun a => (draw (K a)).run) := by
  choose G g e using h
  refine ⟨_,Performs.mix i G g,fun a ρ => ?_⟩
  simp only [draw_run,Physical.average,e]



end Marginal.Trees
end

/-! A tape is an accounting device. Every use is funded by a separate
word of actual Bell pairs in a finite stock of exactly b levels. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire Marginal.Hash
variable {Ω J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {U : J → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {v : Product U → ℂ} {π : J → J} {b s t n d : ℕ}
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z]


def store (b : ℕ) (a : Ω → Tape v t) : Pool J Ω where
  Slot := Fin t × Fin b × Link v
  ends x := x.2.2.val
  label ω x := a ω x.2.2 x.2.1 x.1

def block (a : Ω → Tape v t) (n : ℕ) (e : Link v) : Pool J Ω where
  Slot := Fin t
  ends _ := e.val
  label ω := a ω e n

lemma journey_paid (a : Ω → Tape v t) {i j : J} (p : Journey v i j n) :
    Paid (store n a) (singleLab i (Word (Fin t))) (singleLab j (Word (Fin t)))
      (fun ω => (route (a ω) p).run) := by
  induction p with
  | stay =>
    have g := (Performs.idle (singleLab i (Word (Fin t)))).provided
      (T:=(store 0 a).layout) (Pool.branch_ok (store 0 a))
    exact g.change (fun ω => (Wire.idle_run (X:=Word (Fin t))).symm)
  | @hop j k n p edge ih =>
    let e : Link v := ⟨(j,k),edge⟩
    have h : Paid (block a n e) (singleLab j (Word (Fin t))) (singleLab k (Word (Fin t)))
        (fun ω => (hop (a ω e n)).run) := hop_with_bank j k (fun ω => a ω e n)
    simp only [route,seq_run]
    refine pay_consecutive ih h
      (fun x => (x.1,x.2.1.castSucc,x.2.2)) ?_ (fun _ => rfl) (fun _ _ => rfl)
      (fun y => (y,Fin.last n,e)) (fun _ _ h => congrArg Prod.fst h)
      (fun _ => rfl) (fun _ _ => rfl) ?_
    · rintro ⟨x,m,l⟩ ⟨y,r,s⟩ h
      rcases Prod.mk.inj h with ⟨rfl,h⟩
      rcases Prod.mk.inj h with ⟨h,rfl⟩
      exact congrArg (fun h => (x,h,l)) (Fin.castSucc_injective _ h)
    · intro x y h
      exact Fin.castSucc_ne_last _ (congrArg (fun s : Fin t × Fin (n+1) × Link v => s.2.1) h)

lemma flight_paid (a : Ω → Tape v t) (R : Roads v π b) [Inhabited X]
    (h : Fintype.card X ≤ 2^t) {i j : J} (he : π i = π j) :
    Paid (store b a) (singleLab i X) (singleLab j X)
      (fun ω => (flight R X h he (a ω)).run) := by
  let u := pad X t h
  have hs := journey_paid a (R.trip i j he)
  have hp := (hs.before (Performs.by_lab i (embed u u.injective))).after (Performs.by_lab j (unpad u))
  simp only [flight,send,seq_run]
  refine pay_subset hp (fun x => (x.1,Fin.castLE (R.bound i j he) x.2.1,x.2.2)) ?_
    (fun _ => rfl) (fun _ _ => rfl)
  rintro ⟨x,m,l⟩ ⟨y,r,s⟩ hg
  rcases Prod.mk.inj hg with ⟨rfl,hg⟩
  rcases Prod.mk.inj hg with ⟨hm,rfl⟩
  exact congrArg (fun z => (x,z,l)) (Fin.ext (congrArg (fun z : Fin b => z.val) hm))

abbrev Funded (b : ℕ) (a : Ω → Tape v t) (P : Layout J X) (Q : Layout J Y)
    (F : Ω → Step X Y) := Paid (store b a) P Q (fun ω => (F ω).run)

variable {a : Ω → Tape v t} {P : Layout J X} {Q : Layout J Y} {T : Layout J Z}
  {F : Ω → Step X Y} {G : Ω → Step Y Z}

theorem widen [Nonempty X] (u : Fin s ↪ Fin t)
    (h : Funded b (fun ω => segment (a ω) u) P Q F) : Funded b a P Q F := by
  refine pay_subset h (fun i => (u i.1,i.2)) ?_ (fun _ => rfl) (fun _ _ => rfl)
  exact Function.Injective.prodMap u.injective Function.injective_id

theorem consecutively [Nonempty X] {a : Ω → Tape v (s+t)}
    (h : Funded b (fun ω => left (a ω)) P Q F)
    (g : Funded b (fun ω => right (a ω)) Q T G) :
    Funded b a P T (fun ω => seq (F ω) (G ω)) := by
  have hc := pay_consecutive (R:=store b a) h g
    (fun i => (Fin.castAdd t i.1,i.2)) (Function.Injective.prodMap (Fin.castAddEmb t).injective Function.injective_id)
    (fun _ => rfl) (fun _ _ => rfl)
    (fun j => (Fin.natAdd s j.1,j.2)) (Function.Injective.prodMap (Fin.natAddEmb s).injective Function.injective_id)
    (fun _ => rfl) (fun _ _ => rfl)
    (fun i j h => apart i.1 j.1 (congrArg Prod.fst h))
  exact hc.change (fun _ => (seq_run _ _).symm)



end Marginal.Trees
end

/-! Channel wiring with ordinary local maps and arbitrary inert
references. Registers are relocated by tensoring real paid paths. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire Marginal.Hash
variable {Ω J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {U : J → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {v : Product U → ℂ} {π : J → J} {b s t n d : ℕ}
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z]

variable {P : Layout J X} {Q : Layout J Y} {T : Layout J Z}
  {a : Ω → Tape v t} {F : Ω → Step X Y}

theorem fund_before (h : Funded b a P Q F)
    {G : Step Z X} (g : Performs T P G.run) :
    Funded b a T Q (fun ω => seq G (F ω)) :=
  (h.before g).change (fun _ => (seq_run _ _).symm)

theorem fund_after (h : Funded b a P Q F)
    {G : Step Y Z} (g : Performs Q T G.run) :
    Funded b a P T (fun ω => seq (F ω) G) :=
  (h.after g).change (fun _ => (seq_run _ _).symm)

lemma LocalPermutation.embed [Nonempty X] {e : X ≃ Y} (h : LocalPermutation P Q e) :
    Performs P Q (Wire.embed e e.injective).run := by
  have he : (Wire.embed e e.injective).run = relabel e.symm := by
    funext ρ;rw [Wire.embed,single_run,wire_conj]
  rw [he];exact h.doIt

lemma beside_expand (Y : Type) [Fintype Y] [DecidableEq Y] (F : Step X X) :
    (beside Y F).run = expand Y F.run := by
  funext ρ
  ext x y
  change (∑ i, substate (F.K i ⊗ₖ (1:Op Y)) ρ) x y = _
  rw [Matrix.sum_apply,expand,of_apply,Step.run,action,Matrix.sum_apply]
  apply sum_congr rfl;intro i _
  rw [← expand_single];rfl

lemma fund_onReg [Nonempty X] [Nonempty Y] [Nonempty Z] {Q : Layout J X}
    {P' Q' : Layout J Z} {F : Ω → Step X X}
    (h : Funded b a P Q F) (e : Z ≃ X × Y) (W : Layout J Y)
    (hu : LocalPermutation P' (P.pair W) e)
    (hv : LocalPermutation Q' (Q.pair W) e) :
    Funded b a P' Q' (fun ω => onReg e (F ω)) := by
  have g : Funded b a (P.pair W) (Q.pair W) (fun ω => beside Y (F ω)) :=
    (h.ref W).change (fun _ => (beside_expand Y _).symm)
  exact fund_after (fund_before g hu.embed) hv.back.embed

def distributed (lab : L → J) (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] :=
  many (X:=D) (fun i => singleLab (lab i) (D i))

@[simp] lemma distributed_agree [∀ i, Nonempty (D i)] (lab : L → J) (j : J) (x y : Product D) :
    (distributed lab D).account j x = (distributed lab D).account j y ↔ ∀ i,j=lab i → x i=y i := by
  unfold distributed
  erw [many_agree]
  simp only [single_agree]

variable [∀ i, Inhabited (D i)]

theorem scatter (R : Roads v π b) (cap : ∀ i,Fintype.card (D i) ≤ 2^d)
    (f g : L → J) (h : ∀ i,π (f i)=π (g i)) (a : Ω → Tape v (Fintype.card L*d)) :
    Funded b a (distributed f D) (distributed g D)
    (fun ω => simultaneous (D:=D) (fun i =>
        flight R (D i) (cap i) (h i) (segment (a ω) (part i d)))) := by
  let M (i : L) := store b (fun ω => segment (a ω) (part i d))
  have he := pay_parallel (D:=D) M
    (fun i => singleLab (f i) (D i)) (fun i => singleLab (g i) (D i))
    (fun ω i => (flight R (D i) (cap i) (h i) (segment (a ω) (part i d))).toOps)
    (fun i => flight_paid (fun ω => segment (a ω) (part i d)) R (cap i) (h i))
  refine pay_subset he (N:=store b a) (fun x => (part x.1 d x.2.1,x.2.2)) ?_
    (fun _ => rfl) (fun _ _ => rfl)
  rintro ⟨i,x,u⟩ ⟨j,y,w⟩ hs
  obtain ⟨hxy,hw⟩ := Prod.mk.inj hs
  obtain ⟨rfl,rfl⟩ := distinct_parts hxy
  cases hw;rfl

theorem deliver_paid (W : Fleet v π b L) (cap : ∀ i,Fintype.card (D i) ≤ 2^d)
    (a : Ω → Tape v (Fintype.card L*d)) :
    Funded b a (distributed W.hub D) (distributed W.lab D) (fun ω => deliver W cap (a ω)) :=
  scatter W.R cap _ _ W.within _

theorem collect_paid (W : Fleet v π b L) (cap : ∀ i,Fintype.card (D i) ≤ 2^d)
    (a : Ω → Tape v (Fintype.card L*d)) :
    Funded b a (distributed W.lab D) (distributed W.hub D) (fun ω => collect W cap (a ω)) :=
  scatter W.R cap _ _ (fun i => (W.within i).symm) _




end Marginal.Trees
end

/-! Fresh work registers and discards, even when distributed across
the laboratories. Basis permutations are checked for locality. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}


theorem Performs.localEmbedding (P : Layout L X) (Q : Layout L Y)
    (e : X → Y) (hi : Function.Injective e)
    (f : ∀ i,P.R.dim i → Q.R.dim i) (hf : ∀ i,Function.Injective (f i))
    (he : ∀ i x,f i (P.account i x) = Q.account i (e x)) :
    Performs P Q (Wire.embed e hi).run := by
  have ha := Dialogue.fixed (A:=P.R) (B:=Q.R) (fun i => wire (f i)) (fun i => wire_unit (hf i))
  rw [coordinate_wire (A:=P.R) (B:=Q.R)] at ha
  have hu : wire (fun x : Sys P.R => fun i => f i (x i)) =
      (wire e).submatrix Q.place.symm P.place.symm := by
    ext y x
    obtain ⟨a,rfl⟩ := P.place.surjective x
    obtain ⟨b,rfl⟩ := Q.place.surjective y
    have hw : (fun i => f i (P.place a i)) = Q.place (e a) := funext fun i => he i a
    simp only [wire_apply,submatrix_apply,hw,Q.place.injective.eq_iff,Equiv.symm_apply_apply]
  rw [hu] at ha
  exact ⟨_,ha,fun ρ => by rw [chart_substate,Wire.embed,single_run]⟩

theorem local_put (P : Layout L X) (Q : Layout L Y) (u : Y) :
    Performs P (P.pair Q) (put u).run :=
  Performs.localEmbedding P (P.pair Q) (fun x => (x,u))
    (fun _ _ h => congrArg Prod.fst h)
    (fun i x => (x,Q.account i u))
    (fun _ _ _ h => congrArg Prod.fst h) (fun _ _ => rfl)

theorem local_erase [Nonempty X] [Nonempty Y] (P : Layout L X) (Q : Layout L Y) :
    Performs (P.pair Q) P (Wire.erase X Y).run := by
  let e : X × Unit ≃ X := ⟨Prod.fst,fun x => (x,()),fun _ => rfl,fun _ => rfl⟩
  have h : LocalPermutation (P.pair (scalar L)) P e := by
    intro i x y
    rw [pair_agree]
    exact and_iff_left (show (scalar L).account i x.2 = (scalar L).account i y.2 from rfl)
  have hi := ((Performs.clearIt Q).pass P).thenDo h.doIt
  have hz : relabel e.symm ∘ second X (forget (X:=Y)) = (Wire.erase X Y).run := by
    funext ρ
    ext x y
    rw [erase_run];rfl
  exact hz ▸ hi

theorem stationary [Nonempty X] (P : Layout L X) {f : X → X}
    (h : Function.Involutive f)
    (e : ∀ i x y,P.account i x=P.account i y → P.account i (f x)=P.account i (f y)) :
    Performs P P (Wire.embed f h.injective).run := by
  let g : X ≃ X := ⟨f,f,h,h⟩
  have hg : LocalPermutation P P g := by
    intro i x y
    refine ⟨e i x y,fun he => ?_⟩
    simpa only [g,Equiv.coe_fn_mk,h x,h y] using e i (f x) (f y) he
  exact hg.embed

lemma Performs.isolate {R : Layout L X} {F : Op X → Op Y}
    (h : Performs P Q F) (e : ∀ i x y,R.account i x=R.account i y ↔ P.account i x=P.account i y)
    [Nonempty X] : Performs R Q F := (coincident e).thenDo h



end Marginal.Trees
end

/-! Laboratory placement of all address and data wires while a single
query is in flight. Access to the local data block is only by a local
controlled swap. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire Marginal.Hash
variable {Ω J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {U : J → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {v : Product U → ℂ} {π : J → J} {b s t n d : ℕ}
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z]

variable {A : Type} [Fintype A] [DecidableEq A] {S : Finset A} [∀ i,Zero (D i)]
variable {F : Fleet v π b L}

def memory (f : L → J) (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    (A : Type) [Fintype A] [DecidableEq A] :=
  many (X:=fun _ : A => Product D) (fun _ => distributed f D)

def workAt (r : J) (f : L → J) (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    (S : Finset A) : Layout J (Work D S) :=
  (singleLab r (Option S)).pair (memory f D A)

def scratchAt (a p : L → J) (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    (S : Finset A) : Layout J (Scratch D S) :=
  (distributed a (fun _ => Option S)).pair (distributed p D)

def dockAt (r : J) (f a p : L → J) (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    (S : Finset A) : Layout J (Dock D S) :=
  (workAt r f D S).pair (scratchAt a p D S)

def storageAt (f : L → J) (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    (S : Finset A) : Layout J (Storage D S) :=
  (memory f D A).pair (distributed f (fun _ => Option S))

def openedAt (r : J) (f : L → J) (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    (S : Finset A) : Layout J (Opened D S) :=
  (singleLab r (Option S × Product D)).pair (storageAt f D S)

lemma fan_local (r : J) (f g : L → J) (hr : ∀ i,g i=r) :
    Performs (dockAt r f g f D S) (dockAt r f g f D S)
      (Wire.embed fan fan_pair.injective).run := by
  apply stationary _ fan_pair
  intro j x y
  simp only [dockAt,workAt,scratchAt,pair_agree,single_agree,distributed_agree,fan]
  rintro ⟨⟨h,u⟩,c,p⟩
  refine ⟨⟨h,u⟩,?_,p⟩
  intro i e
  simp only [Routing.share,h (e.trans (hr i)),c i e]

lemma cross_local (r : J) (f : L → J) :
    Performs (dockAt r f f f D S) (dockAt r f f f D S)
      (Wire.embed cross cross_pair.injective).run := by
  apply stationary _ cross_pair
  intro j x y
  simp only [dockAt,workAt,scratchAt,memory,pair_agree,many_agree,single_agree,distributed_agree]
  rintro ⟨⟨h,u⟩,c,p⟩
  have q (i : L) (e : j=f i) :
      Routing.switch (x.2.1 i) ((fun t => x.1.2 t i),x.2.2 i) =
      Routing.switch (y.2.1 i) ((fun t => y.1.2 t i),y.2.2 i) := by
    rw [c i e,p i e,show (fun t => x.1.2 t i) = (fun t => y.1.2 t i) from
      funext (fun t => u t i e)]
  exact ⟨⟨h,fun t i e => congrFun (congrArg Prod.fst (q i e)) t⟩,c,
    fun i e => congrArg Prod.snd (q i e)⟩

lemma addresses_local (r : J) (f a p : L → J) :
    LocalPermutation (dockAt r f a p D S)
      ((distributed a (fun _ => Option S)).pair ((workAt r f D S).pair (distributed p D)))
      addresses := by
  intro i x y
  simp only [dockAt,scratchAt,pair_agree,addresses,Equiv.coe_fn_mk]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

lemma sites_local (r : J) (f a p : L → J) :
    LocalPermutation (dockAt r f a p D S)
      ((distributed p D).pair ((workAt r f D S).pair (distributed a (fun _ => Option S))))
      sites := by
  intro i x y
  simp only [dockAt,scratchAt,pair_agree,sites,Equiv.coe_fn_mk]
  exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

lemma locate_local (r : J) (f g : L → J) (hr : ∀ i,g i=r) :
    LocalPermutation (dockAt r f f g D S) (openedAt r f D S) locate := by
  intro j x y
  simp only [dockAt,workAt,scratchAt,openedAt,storageAt,pair_agree,single_agree,
    distributed_agree,locate,Equiv.coe_fn_mk,Prod.mk.injEq,hr]
  constructor
  · rintro ⟨⟨h,u⟩,c,p⟩
    exact ⟨fun e => ⟨h e,funext fun i => p i e⟩,u,c⟩
  rintro ⟨h,u,c⟩
  exact ⟨⟨fun e => (h e).1,u⟩,c,fun i e => congrFun (h e).2 i⟩




end Marginal.Trees
end

/-! Executability of a round trip with arbitrary noise, paid for by
the disjoint slices of the same initial Bell bank. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire Marginal.Hash
variable {Ω J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {U : J → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {v : Product U → ℂ} {π : J → J} {b s t n d : ℕ}
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z]

variable {A : Type} [Fintype A] [DecidableEq A] {S : Finset A} [∀ i,Zero (D i)]
variable {F : Fleet v π b L}

local instance ordinary (i : L) : Inhabited (D i) := ⟨0⟩

theorem backwards [Nonempty X] {a : Ω → Tape v (s+t)}
    {P : Layout J X} {Q : Layout J Y} {T : Layout J Z}
    {G : Ω → Step X Y} {H : Ω → Step Y Z}
    (h : Funded b (fun ω => right  (a ω)) P Q G)
    (g : Funded b (fun ω => left  (a ω)) Q T H) :
    Funded b a P T (fun ω => seq (G ω) (H ω)) := by
  have hc := pay_consecutive (R:=store b a) h g
    (fun j => (Fin.natAdd s j.1,j.2))
      (Function.Injective.prodMap (Fin.natAddEmb s).injective Function.injective_id)
    (fun _ => rfl) (fun _ _ => rfl)
    (fun i => (Fin.castAdd t i.1,i.2))
      (Function.Injective.prodMap (Fin.castAddEmb t).injective Function.injective_id)
    (fun _ => rfl) (fun _ _ => rfl)
    (fun j i h => apart i.1 j.1 (congrArg Prod.fst h.symm))
  exact hc.change (fun _ => (seq_run _ _).symm)

theorem go_paid (r : J) (hr : ∀ i,F.hub i=r)
    (cap : ∀ i,Fintype.card (D i) ≤ 2^d) (S : Finset A) (a : Ω → Tape v (turn L d S)) :
    Funded b a (workAt r F.lab D S) (openedAt r F.lab D S) (fun ω => go F cap S (a ω)) := by
  have p := (local_put (workAt r F.lab D S) (scratchAt F.hub F.lab D S) (blank D S)).thenDo
    (fan_local (D:=D) (S:=S) r F.lab F.hub hr)
  have c := fund_onReg (deliver_paid (D:=fun _ => Option S) F
    (fun _ => Physical.address_qubits S) (fun ω => left (s:=addrBits L S) (t:=Fintype.card L*d) (a ω)))
    addresses ((workAt r F.lab D S).pair (distributed F.lab D))
    (addresses_local _ _ _ _) (addresses_local _ _ _ _)
  have u := fund_onReg (collect_paid F cap (fun ω => right (s:=addrBits L S) (t:=Fintype.card L*d) (a ω)))
    sites ((workAt r F.lab D S).pair (distributed F.lab (fun _ => Option S)))
    (sites_local _ _ _ _) (sites_local _ _ _ _)
  have hp : Performs (workAt r F.lab D S) (dockAt r F.lab F.hub F.lab D S)
      (seq (put (blank D S)) (Wire.embed fan fan_pair.injective)).run := by
    rw [seq_run];exact p
  exact fund_after (consecutively (a:=a) (s:=addrBits L S) (t:=Fintype.card L*d)
    (fund_after (fund_before c hp) (cross_local r F.lab)) u)
    (locate_local r F.lab F.hub hr).embed

theorem back_paid (r : J) (hr : ∀ i,F.hub i=r)
    (cap : ∀ i,Fintype.card (D i) ≤ 2^d) (S : Finset A) (a : Ω → Tape v (turn L d S)) :
    Funded b a (openedAt r F.lab D S) (workAt r F.lab D S) (fun ω => back F cap S (a ω)) := by
  have c := fund_onReg (collect_paid (D:=fun _ => Option S) F
    (fun _ => Physical.address_qubits S) (fun ω => left (s:=addrBits L S) (t:=Fintype.card L*d) (a ω)))
    addresses ((workAt r F.lab D S).pair (distributed F.lab D))
    (addresses_local _ _ _ _) (addresses_local _ _ _ _)
  have u := fund_onReg (deliver_paid F cap (fun ω => right (s:=addrBits L S) (t:=Fintype.card L*d) (a ω)))
    sites ((workAt r F.lab D S).pair (distributed F.lab (fun _ => Option S)))
    (sites_local _ _ _ _) (sites_local _ _ _ _)
  exact fund_after (fund_after
    (backwards (a:=a) (s:=addrBits L S) (t:=Fintype.card L*d)
      (fund_after (fund_before u (locate_local r F.lab F.hub hr).back.embed)
        (cross_local r F.lab)) c)
    (fan_local r F.lab F.hub hr))
    (local_erase _ _)

theorem beside_do {P : Layout J X} (h : Step X X)
    (u : Performs P P h.run) (R : Layout J Y) :
    Performs (P.pair R) (P.pair R) (beside Y h).run := by
  rw [beside_expand];exact u.carry R

theorem encounter_paid (r : J) (hr : ∀ i,F.hub i=r)
    (cap : ∀ i,Fintype.card (D i) ≤ 2^d) (S : Finset A)
    {I : Type} [Fintype I] (T : I → Option S → Op (Product D))
    (h : ∀ a,∑ i, (T i a)ᴴ * T i a = 1) (a : Ω → Tape v (two L d S)) :
    Funded b a (workAt r F.lab D S) (workAt r F.lab D S)
      (fun ω => encounter F cap S T h (a ω)) :=
  consecutively (a:=a) (s:=turn L d S) (t:=turn L d S)
    (fund_after (go_paid r hr cap S _) (beside_do _ (Performs.by_lab r (hub T h))
      (storageAt F.lab D S))) (back_paid r hr cap S _)




end Marginal.Trees
end

/-! Local preparation and final erasure of the search address. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}


def seedColumn (u : X → ℝ) : Matrix X Unit ℂ := Matrix.of fun x _ => u x

lemma seed_unit (u : X → ℝ) (h : ∑ x,u x*u x = 1) :
    (seedColumn u)ᴴ * seedColumn u = 1 := by
  ext x y
  cases x;cases y
  rw [Matrix.one_apply_eq,Matrix.mul_apply]
  exact mode_unit u h

lemma seed_tensor (u : X → ℝ) :
    (seedColumn u ⊗ₖ (1:Op Y)) * wire (fstUnitor Y).symm = inputM u Y := by
  ext ⟨x,y⟩ z
  rw [wire_right,kronecker_apply]
  rfl

lemma input_local [Nonempty Y] (i : L) (Q : Layout L Y)
    (u : X → ℝ) (h : ∑ x,u x*u x = 1) :
    Performs Q ((singleLab i X).pair Q) (single _ (input_unit u h Y)).run := by
  have hw := (unitor_local i Q).back.doIt
  have he := (Performs.by_lab i (single _ (seed_unit u h))).carry Q
  have hc := hw.thenDo he
  have eq : expand Y (single _ (seed_unit u h)).run ∘ relabel (fstUnitor Y) =
      (single _ (input_unit u h Y)).run := by
    rw [show (single _ (seed_unit u h)).run = substate (seedColumn u) from funext (single_run _ _),
      expand_single,show relabel (fstUnitor Y) = substate (wire (fstUnitor Y).symm) from (wire_conj (fstUnitor Y).symm).symm]
    funext ρ
    rw [Function.comp_apply,substate_mul,seed_tensor,single_run]
  exact eq ▸ hc

lemma read_local [Nonempty X] [Nonempty Y] (i : L) (Q : Layout L Y) :
    Performs ((singleLab i X).pair Q) Q (readOut X Y).run := by
  let U := singleLab i X
  have h := (Performs.switch U Q).thenDo (local_erase Q U)
  have e : (Wire.erase Y X).run ∘ relabel (Equiv.prodComm Y X) = (readOut X Y).run := by
    funext ρ; ext y z
    rw [Function.comp_apply,erase_run]
    simp only [readOut,Step.run,action,Matrix.sum_apply,substate,conjTranspose_conjTranspose,
      wire_right,wire_left]
    rfl
  exact e ▸ h

/-- The empty-party component has scalar dimension and can require
no communication or private ancillas. -/
lemma atom_id [Subsingleton X] (F : Step X X) : F.run = id := by
  funext ρ;ext x y
  have hz : (∑ b, star (F.K b x x) * F.K b x x) = 1 := by
    letI : Unique X := ⟨⟨x⟩,fun _ => Subsingleton.elim ..⟩
    have h := congrArg (fun M : Op X => M x x) F.tp
    simp only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_unique,Matrix.one_apply_eq,
      conjTranspose_apply] at h
    exact h
  have hy := Subsingleton.elim y x
  subst y
  letI : Unique X := ⟨⟨x⟩,fun _ => Subsingleton.elim ..⟩
  change (∑ b,substate (F.K b) ρ) x x = ρ x x
  simp only [Matrix.sum_apply,substate,Matrix.mul_apply,Fintype.sum_unique,conjTranspose_apply]
  calc
    _ = (∑ b, star (F.K b x x) * F.K b x x) * ρ x x := by
      rw [Finset.sum_mul];apply sum_congr rfl;intro b _;change F.K b x x * ρ x x * star (F.K b x x) = _;ring
    _ = _ := by rw [hz,one_mul]




end Marginal.Trees
end

/-! Induction over query count, then over the entire command language.
A consuming script acts on arbitrary unmeasured input registers. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire Marginal.Hash
variable {Ω J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {U : J → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {v : Product U → ℂ} {π : J → J} {b s t n d : ℕ}
  {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z]

variable {A : Type} [Fintype A] [DecidableEq A] {S : Finset A} [∀ i,Zero (D i)]
variable {F : Fleet v π b L}

variable {W : A → Op (Product D)}

theorem kick_paid (r : J) (hr : ∀ i,F.hub i=r)
    (cap : ∀ i,Fintype.card (D i) ≤ 2^d) (S : Finset A)
    (hW : ∀ i,(W i)ᴴ * W i = 1) (a : Ω → Tape v (two L d S)) :
    Funded b a (workAt r F.lab D S) (workAt r F.lab D S)
      (fun ω => kick F cap S hW (a ω)) :=
  fund_after (encounter_paid r hr cap S _ _ a)
    (beside_do _ (Performs.by_lab r _) (memory F.lab D A))

theorem search_paid (r : J) (hr : ∀ i,F.hub i=r)
    (cap : ∀ i,Fintype.card (D i) ≤ 2^d) (S : Finset A)
    (hW : ∀ i,(W i)ᴴ * W i = 1) (n : ℕ) (a : Ω → Tape v (two L d S*n)) :
    Funded b a (memory F.lab D A) (workAt r F.lab D S)
      (fun ω => search F cap S hW n (a ω)) := by
  induction n with
  | zero =>
    simp only [Wire.search]
    exact (input_local r _ (pulse S) (pulse_unit S)).provided (Pool.branch_ok _)
  | succ n ih =>
    simp only [Wire.search]
    exact consecutively (a:=a) (s:=two L d S*n) (t:=two L d S)
      (ih _) (kick_paid r hr cap S hW _)

theorem cell_paid (r : J) (hr : ∀ i,F.hub i=r)
    (cap : ∀ i,Fintype.card (D i) ≤ 2^d) (S : Finset A)
    (hW : ∀ i,(W i)ᴴ * W i = 1) (a : Ω → Tape v (costCell L d S)) :
    Funded b a (memory F.lab D A) (memory F.lab D A)
      (fun ω => implementCell F cap S hW (a ω)) :=
  fund_after (consecutively (a:=a) (s:=two L d S*queries S.card) (t:=two L d S)
    (search_paid r hr cap S hW _ _) (encounter_paid r hr cap S _ _ _))
    (read_local r _)

variable {cap : ∀ i,Fintype.card (D i) ≤ 2^d} {hW : ∀ i,(W i)ᴴ * W i = 1}

theorem execute_paid (C : Command F cap hW n) (a : Ω → Tape v (2*n)) :
    Funded b a (memory F.lab D A) (memory F.lab D A)
      (fun ω => execute C (a ω)) := by
  classical
  cases isEmpty_or_nonempty L with
  | inl h =>
    have e (ω : Ω) : (execute C (a ω)).run = id := atom_id _
    exact ((Performs.idle _).provided (Pool.branch_ok _)).change (fun ω => (e ω).symm)
  | inr h =>
    let r := F.hub h.some
    have hr : ∀ i, F.hub i=r := fun i => F.same i _
    induction C with
    | skip =>
      simp only [execute]
      have g := (Performs.idle (memory F.lab D A)).provided (T:=(store b a).layout)
        (Pool.branch_ok (store b a))
      exact g.change (fun _ => (Wire.idle_run (X:=A → Product D)).symm)
    | cell S =>
      simp only [execute]
      exact widen (Fin.castLEEmb (cost_bound L d S)) (cell_paid r hr cap S hW _)
    | @sequence s t x y ih ig =>
      simp only [execute]
      refine widen (Fin.castLEEmb (Nat.mul_add 2 s t).ge) ?_
      exact consecutively (s:=2*s) (t:=2*t) (ih _) (ig _)
    | random I fi ni f ih =>
      letI := fi
      letI := ni
      simp only [execute]
      exact pay_draw r _ (fun ω i => execute (f i) (a ω)) _ _ (fun i => ih i a)
    | resize hu C ih =>
      simp only [execute]
      exact widen (Fin.castLEEmb (Nat.mul_le_mul_left 2 hu)) (ih _)



end Marginal.Trees
end

/-! The channel consumes real Bell words. The slot injection in the
finite compiler becomes the subpool admission check for each wire. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Seed.Recipe
open Marginal.Hash Marginal.Trees Marginal.Wire
variable {L A : Type} [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]
  {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Zero (D i)]
  {v : Product D → ℂ} {S : Source (Product D)} (T : Recipe S v)

def grouped (π : L → L) (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    (A : Type) [Fintype A] [DecidableEq A] :=
  many (X:=fun c => A → Local π D c)
    (fun c => memory (fun i : Fiber π c => i.val) (fun i => D i.val) A)

lemma grid_local (π : L → L) :
    LocalPermutation (memory id D A) (grouped π D A) (grid π D A).symm := by
  intro l x y
  simp only [memory,grouped,many_agree,distributed_agree,id_eq]
  constructor
  · intro h c i j e
    change group π D (x i) c j = group π D (y i) c j
    rw [group_apply,group_apply];exact h i j.val e
  intro h i j e
  have he := h (π j) i ⟨j,rfl⟩ e
  change group π D (x i) (π j) ⟨j,rfl⟩ = group π D (y i) (π j) ⟨j,rfl⟩ at he
  rw [group_apply,group_apply] at he
  exact he

def depot : Pool L T.World where
  Slot := Link v × T.Bits
  ends s := s.1.val
  label a s := T.labelAt a s.1 s.2

def pulled (c : L) := store T.b (fun a => T.feed a c)
def assigned : (Pool.pile T.pulled).Slot → T.depot.Slot :=
  fun x => (x.2.2.2,T.location (⟨x.1,x.2.1⟩,x.2.2.1))

theorem inventory_unique : Function.Injective T.assigned := by
  rintro ⟨c,i,j,e⟩ ⟨d,p,q,f⟩ hh
  have ht := Prod.mk.inj hh
  have h₁ := T.assigned_once ht.2
  change ((⟨c,i⟩:T.Ticket),j) = (⟨d,p⟩,q) at h₁
  rcases Prod.mk.inj h₁ with ⟨h₂,rfl⟩
  cases h₂
  have ef : e=f := ht.1
  cases ef;rfl

def assemble (C : T.Script) (a : T.World) (ρ : Op (T.Sites → Product D)) :=
  relabel (grid T.π D T.Sites).symm ((parallel (D:=fun c => T.Sites → Local T.π D c)
    (T.through C a)).run (relabel (grid T.π D T.Sites) ρ))

lemma assemble_paid (C : T.Script) :
    Paid T.depot (memory id D T.Sites) (memory id D T.Sites) (T.assemble C) := by
  let Q := fun c => memory (fun i : Fiber T.π c => i.val) (fun i => D i.val) T.Sites
  have h := pay_parallel (D:=fun c => T.Sites → Local T.π D c) T.pulled Q Q
    (T.through C) (fun c => execute_paid (C c) (fun a => T.feed a c))
  have p := grid_local (A:=T.Sites) (D:=D) T.π
  refine pay_subset ((h.before p.doIt).after p.back.doIt) T.assigned T.inventory_unique
    (fun _ => rfl) ?_
  rintro a ⟨c,i,j,e⟩
  exact (T.feed_at a c e j i).symm

def racks : Layout L T.Resources :=
  many (X:=fun _ : Link v => Pair T.Bits) (fun e => ends e.val.1 e.val.2 T.Bits)

def expose : T.Resources ≃ T.depot.Bulk where
  toFun x p := positions T.Bits (x p.1) p.2
  invFun x e := (positions T.Bits).symm (fun i => x (e,i))
  left_inv x := by funext e;exact (positions T.Bits).symm_apply_apply (x e)
  right_inv x := by funext e;exact congrFun ((positions T.Bits).apply_symm_apply (fun i => x (e.1,i))) _

lemma expose_local : LocalPermutation T.racks T.depot.layout T.expose := by
  intro l x y
  rw [racks,Pool.layout,many_agree,many_agree]
  have eq (e : Link v) := positions_local e.val.1 e.val.2 T.Bits l (x e) (y e)
  constructor
  · intro h p
    exact (many_agree _ _ _ _ |>.mp ((eq p.1).mp (h p.1))) p.2
  intro h e
  apply (eq e).mpr
  rw [many_agree]
  exact fun i => h (e,i)

lemma expose_branch (a : T.World) :
    relabel T.expose.symm (T.wordState a) = T.depot.branch a := by
  have he : T.wordState a = relabel T.expose (T.depot.branch a) := by
    rw [stock_factor]
    ext x y
    exact (Fintype.prod_prod_type (fun p : Link v × T.Bits =>
      phi (T.labelAt a p.1 p.2) (T.expose x p) (T.expose y p))).symm
  rw [he,relabel_cancel']

theorem controlled (C : T.Script) :
    Uses T.racks T.wordState (memory id D T.Sites) (memory id D T.Sites) (T.assemble C) :=
  (T.assemble_paid C).pay T.expose_local.doIt T.expose_branch

theorem decode_tree (C : T.Script) :
    ∃ G, Performs ((memory id D T.Sites).pair T.racks) (memory id D T.Sites) G ∧
      G (copiesOf (Fin T.repeats) T.bulk.ρ ⊗ₖ T.input) = T.produce C := by
  obtain ⟨g,h,e⟩ := (T.controlled C).average T.weightOf
  refine ⟨g,h,?_⟩
  rw [T.unobserved_mixture,e]
  rfl




end Marginal.Seed.Recipe
end

/-! Exact state conversion by a finite classical transcript of local
instruments. This is a data-free, unassisted relation. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}


def Makes (P : Layout L X) (ρ : Op X) (Q : Layout L Y) (σ : Op Y) :=
  ∃ F, Performs P Q F ∧ F ρ = σ

variable {ρ : Op X} {σ : Op Y} {μ : Op U} {ν : Op V}

lemma Makes.same (P : Layout L X) (ρ : Op X) : Makes P ρ P ρ := ⟨id,.idle _,rfl⟩

lemma Makes.trans (h : Makes P ρ Q σ) (k : Makes Q σ T μ) : Makes P ρ T μ := by
  obtain ⟨F,g,rfl⟩ := h
  obtain ⟨G,u,rfl⟩ := k
  exact ⟨_,g.thenDo u,rfl⟩

lemma Makes.chart [Nonempty X] {e : X ≃ Y} (h : LocalPermutation P Q e) :
    Makes P ρ Q (relabel e.symm ρ) := ⟨_,h.doIt,rfl⟩

lemma Makes.coincide [Nonempty X] {Q : Layout L X}
    (h : ∀ i x y,P.account i x=P.account i y ↔ Q.account i x=Q.account i y) :
    Makes P ρ Q ρ := ⟨_,coincident h,rfl⟩

lemma Makes.pair [Nonempty Y] [Nonempty U] [Nonempty V]
    (h : Makes P ρ Q σ) (g : Makes T μ J ν) :
    Makes (P.pair T) (ρ ⊗ₖ μ) (Q.pair J) (σ ⊗ₖ ν) := by
  obtain ⟨F,hf,rfl⟩ := h
  obtain ⟨G,hg,rfl⟩ := g
  exact ⟨_,(hf.carry T).thenDo (hg.pass Q),by
    rw [Function.comp_apply,expand_tensor hf,second_tensor hg]⟩

section many
variable {I : Type} [Fintype I] [DecidableEq I]
    {D E : I → Type}
    [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
    [∀ i,Fintype (E i)] [∀ i,DecidableEq (E i)] [∀ i,Nonempty (E i)]

lemma Makes.across {P : ∀ i,Layout L (D i)} {Q : ∀ i,Layout L (E i)}
    {ρ : ∀ i,Op (D i)} {σ : ∀ i, Op (E i)}
    (h : ∀ i, Makes (P i) (ρ i) (Q i) (σ i)) :
    Makes (many P) (tensor ρ) (many Q) (tensor σ) := by
  choose F hf he using h
  obtain ⟨G,g,e⟩ := many_run P Q F hf
  exact ⟨_,g,by rw [e];simp_rw [he]⟩

end many
variable {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]

def localArray (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    (I : Type) [Fintype I] [DecidableEq I] : Layout L (I → Product D) :=
  ⟨arrays D I,order D I⟩

lemma array_eq [∀ i,Nonempty (D i)] (I : Type) [Fintype I] [DecidableEq I] (l : L) (x y : I → Product D) :
    (localArray D I).account l x=(localArray D I).account l y ↔
    (memory id D I).account l x=(memory id D I).account l y := by
  rw [memory,many_agree]
  simp only [distributed_agree,id_eq]
  constructor
  · intro h a j e;subst j;exact congrFun h a
  intro h
  exact funext (fun a => h a l rfl)

def copies (I : Type) [Fintype I] (ρ : Op X) : Op (I → X) := tensor (D:=fun _ : I => X) (fun _ => ρ)

def Spends (ρ : Op (Product D)) (n : ℕ) (Q : Layout L X) (σ : Op X) :=
  Makes (memory id D (Fin n)) (copies (Fin n) ρ) Q σ

variable {R : L → Type} [∀ i,Fintype (R i)] [∀ i,DecidableEq (R i)]
    [∀ i, Nonempty (R i)] [∀ i,Nonempty (D i)] {ω : Op (Product R)} {n : ℕ}
    {I : Type} [Fintype I] [DecidableEq I]

theorem exact_native (τ : Op (I → Product D)) :
    native ω D I n τ ↔ Spends ω n (memory id D I) τ := by
  have left : Makes (localArray R (Fin n)) (copies (Fin n) ω)
      (memory id R (Fin n)) (copies (Fin n) ω) := Makes.coincide (array_eq _)
  have right : Makes (memory id D I) τ (localArray D I) τ :=
    Makes.coincide (fun i x y => (array_eq I i x y).symm)
  constructor
  · rintro ⟨F,h,rfl⟩
    have g : Makes (localArray R (Fin n)) (copies (Fin n) ω)
        (localArray D I) (relabel (order D I) (F (independently ω n))) := by
      refine ⟨_,⟨F,h,fun ρ => (relabel_cancel' (order D I)
        (F (relabel (order R (Fin n)).symm ρ))).symm⟩,rfl⟩
    exact (Makes.coincide (fun i x y => (array_eq _ i x y).symm)).trans
      (g.trans (Makes.coincide (array_eq _)))
  intro h
  obtain ⟨G,⟨F,p,q⟩,e⟩ := left.trans (h.trans right)
  refine ⟨F,p,?_⟩
  change τ = relabel (localArray D I).place
    (F (relabel (localArray R (Fin n)).place.symm (copies (Fin n) ω)))
  rw [q,e,relabel_cancel]


end Marginal.Trees
end

/-! Every source copy used by the finite Bell factory and the correlated
repair is charged to the initial raw distributed register. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}
variable {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
    {ρ : Op (Product D)} {n m : ℕ}
    {I Z' : Type} [Fintype I] [DecidableEq I] [Fintype Z'] [DecidableEq Z']
    {σ : Op X} {τ : Op Y}


lemma Spends.follow (h : Spends ρ n P σ) (g : Makes P σ Q τ) : Spends ρ n Q τ :=
  Makes.trans h g

lemma change_order (e : I ≃ Z') :
    Makes (memory id D I) (copies I ρ) (memory id D Z') (copies Z' ρ) := by
  let a := Equiv.arrowCongr e (Equiv.refl (Product D))
  have h : LocalPermutation (memory id D I) (memory id D Z') a := by
    intro j x y
    rw [memory,memory,many_agree,many_agree]
    constructor
    · exact fun q i => q (e.symm i)
    intro q i
    have u := q (e i)
    change (distributed id D).account j (x (e.symm (e i))) =
      (distributed id D).account j (y (e.symm (e i))) at u
    simpa using u
  refine ⟨_,h.doIt,?_⟩
  ext x y
  exact Equiv.prod_comp e (fun i => ρ (x i) (y i))

lemma split_copies :
    Makes (memory id D (I ⊕ Z')) (copies (I ⊕ Z') ρ)
      ((memory id D I).pair (memory id D Z')) (copies I ρ ⊗ₖ copies Z' ρ) := by
  let a := Equiv.sumArrowEquivProdArrow I Z' (Product D)
  have h : LocalPermutation (memory id D (I ⊕ Z'))
      ((memory id D I).pair (memory id D Z')) a := by
    intro j x y
    rw [memory,pair_agree,memory,memory,many_agree,many_agree,many_agree]
    constructor
    · exact fun q => ⟨fun i => q (.inl i),fun i => q (.inr i)⟩
    rintro ⟨p,q⟩ (i|i)
    · exact p i
    · exact q i
  have he : copies (I ⊕ Z') ρ = relabel a (copies I ρ ⊗ₖ copies Z' ρ) := by
    ext x y
    exact Fintype.prod_sum_type (fun i => ρ (x i) (y i))
  exact ⟨_,h.doIt,by rw [he,relabel_cancel']⟩

lemma Spends.pair [Nonempty X] [Nonempty Y]
    (h : Spends ρ n P σ) (k : Spends ρ m Q τ) :
    Spends ρ (n+m) (P.pair Q) (σ ⊗ₖ τ) :=
  (change_order (ρ:=ρ) (finSumFinEquiv (m:=n) (n:=m)).symm).trans
    (split_copies.trans (Makes.pair h k))

lemma batch_copies :
    Makes (memory id D (I × Z')) (copies (I × Z') ρ)
      (many (X:=fun _ : I => Z' → Product D) (fun _ => memory id D Z'))
      (copies I (copies Z' ρ)) := by
  let a := Equiv.curry I Z' (Product D)
  have h : LocalPermutation (memory id D (I × Z'))
      (many (X:=fun _ : I => Z' → Product D) (fun _ => memory id D Z')) a := by
    intro j x y
    simp only [memory,many_agree]
    exact ⟨fun p i k => p (i,k),fun q e => q e.1 e.2⟩
  have he : copies (I × Z') ρ = relabel a (copies I (copies Z' ρ)) := by
    ext x y
    exact Fintype.prod_prod_type (fun i => ρ (x i) (y i))
  exact ⟨_,h.doIt,by rw [he,relabel_cancel']⟩

lemma Spends.batch [Nonempty X] (M : I → Layout L X) (s : I → Op X)
    (h : ∀ i, Spends ρ n (M i) (s i)) :
    Spends ρ (Fintype.card I*n) (many (X:=fun _ => X) M) (tensor (D:=fun _ => X) s) := by
  let e : Fin (Fintype.card I*n) ≃ I × Fin n :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Fintype.equivFin I).symm (Equiv.refl _))
  exact (change_order (ρ:=ρ) e).trans
    (batch_copies.trans (Makes.across (D:=fun _ : I => Fin n → Product D)
      (E:=fun _ => X) (P:=fun _ => memory id D (Fin n)) (Q:=M)
      (ρ:=fun _ => copies (Fin n) ρ) (σ:=s) h))

lemma Spends.series [Nonempty X] (I : Type) [Fintype I] [DecidableEq I]
    (h : Spends ρ n P σ) :
    Spends ρ (Fintype.card I*n) (many (X:=fun _ : I => X) (fun _ => P)) (copies I σ) :=
  Spends.batch (I:=I) (fun _ => P) (fun _ => σ) (fun _ => h)



end Marginal.Trees
end

/-! One kept output of a correlated source block is exactly its partial
trace. No iid assumption on the source outputs enters this step. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}
variable {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
    {ρ : Op (Product D)} {n m : ℕ}
    {I Z' : Type} [Fintype I] [DecidableEq I] [Fintype Z'] [DecidableEq Z']
    {σ : Op X} {τ : Op Y}


lemma Makes.extract [Nonempty X] (P : I → Layout L X) (i : I) (σ : Op (I → X)) :
    Makes (many (X:=fun _ => X) P) σ (P i) (marginal (D:=fun _ => X) i σ) := by
  let e : X × Unit ≃ X := ⟨Prod.fst,fun x => (x,()),fun _ => rfl,fun _ => rfl⟩
  have h : LocalPermutation ((P i).pair (scalar L)) (P i) e := by
    intro j x y
    rw [pair_agree]
    exact and_iff_left (show (scalar L).account j x.2 = (scalar L).account j y.2 from rfl)
  let Z := many (X:=fun _ : Other i => X) (fun j => P j.val)
  have u := (peel (X:=fun _ => X) P i).doIt
  refine ⟨_,(u.thenDo ((Performs.clearIt Z).pass (P i))).thenDo h.doIt,?_⟩
  ext x y
  rw [marginal,Matrix.sum_apply]
  change (∑ r : Other i → X, σ (insertAt (D:=fun _ => X) i r x)
    (insertAt (D:=fun _ => X) i r y)) = _
  rfl

lemma Spends.site {R : L → Type} [∀ i,Fintype (R i)] [∀ i,DecidableEq (R i)]
    [∀ i,Nonempty (R i)] {ω : Op (Product R)} {τ : Op (I → Product D)}
    (h : native ω D I n τ) (i : I) :
    Spends ω n (distributed id D) (marginal (D:=fun _ => Product D) i τ) :=
  ((exact_native τ).mp h).follow (Makes.extract (fun _ => distributed id D) i τ)

lemma Spends.bulk [Nonempty X] (P : Layout L X)
    {σ : Op (I → X)} (h : Spends ρ n (many (X:=fun _ => X) (fun _ : I => P)) σ) :
    Spends ρ (Fintype.card Z'*n)
      (many (X:=fun _ => X) (fun _ : Z' × I => P)) (copiesOf Z' σ) := by
  let e := Equiv.curry Z' I X
  have p : LocalPermutation (many (X:=fun _ => X) (fun _ : Z' × I => P))
      (many (X:=fun _ : Z' => I → X)
        (fun _ => many (X:=fun _ => X) (fun _ : I => P))) e := by
    intro l x y
    simp only [many_agree]
    exact ⟨fun p i k => p (i,k),fun q a => q a.1 a.2⟩
  exact (h.series Z').follow ⟨_,p.back.doIt,rfl⟩



end Marginal.Trees
end

/-! An instrument with public outcome, and its action when an unrelated
register is carried through the public readout. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}
variable {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
    {ρ : Op (Product D)} {n m : ℕ}
    {I Z' : Type} [Fintype I] [DecidableEq I] [Fintype Z'] [DecidableEq Z']
    {σ : Op X} {τ : Op Y}


def kernelAt (P : Layout L X) (Q : Layout L Y) (R : Round P.R Q.R)
    (a : Sys R.labels) : Matrix Y X ℂ := (branchOf R a).submatrix Q.place P.place

lemma kernelAt_undo (R : Round P.R Q.R) (a : Sys R.labels) :
    branchOf R a = (kernelAt P Q R a).submatrix Q.place.symm P.place.symm := by
  ext x y;simp [kernelAt]

lemma one_sum (R : Round P.R Q.R) :
    ∑ a,(kernelAt P Q R a)ᴴ * kernelAt P Q R a = 1 := by
  simp only [kernelAt,conjTranspose_submatrix,submatrix_mul_equiv]
  ext x y
  simp only [Matrix.sum_apply,submatrix_apply]
  rw [← Matrix.sum_apply,round_tp]
  simp only [Matrix.one_apply,P.place.injective.eq_iff]

theorem Performs.respond (R : Round P.R Q.R) (G : Sys R.labels → Op Y → Op U)
    (h : ∀ a, Performs Q T (G a)) :
    Performs P T (fun ρ => ∑ a,G a (substate (kernelAt P Q R a) ρ)) := by
  choose C c e using h
  refine ⟨_,.send R C c,fun ρ => ?_⟩
  rw [announce,relabel_sum]
  apply sum_congr rfl
  intro a _
  rw [kernelAt_undo R a,chart_substate,e]

lemma kernelAt_carry (R : Round P.R Q.R) (T : Layout L U) (a : Sys R.labels) :
    kernelAt (P.pair T) (Q.pair T) (R.carry T.R) a = kernelAt P Q R a ⊗ₖ (1:Op U) := by
  ext ⟨y,u⟩ ⟨x,z⟩
  change branchOf (R.carry T.R) a ((unpair Q.R T.R).symm (Q.place y,T.place u))
    ((unpair P.R T.R).symm (P.place x,T.place z)) = _
  simp only [carry_apply,T.place.injective.eq_iff,kronecker_apply,Matrix.one_apply]
  split <;> simp [kernelAt]

lemma Makes.respond (R : Round P.R Q.R) (T : Layout L U)
    (G : Sys R.labels → Op (Y × U) → Op V)
    (h : ∀ a, Performs (Q.pair T) J (G a)) (ρ : Op X) (ω : Op U) :
    Makes (P.pair T) (ρ ⊗ₖ ω) J (∑ a,G a (substate (kernelAt P Q R a) ρ ⊗ₖ ω)) := by
  refine ⟨_,Performs.respond (P:=P.pair T) (Q:=Q.pair T) (R.carry T.R) G h,?_⟩
  apply sum_congr rfl
  intro a _
  rw [kernelAt_carry]
  simp only [substate,← mul_kronecker_mul,conjTranspose_kronecker,conjTranspose_one,
    Matrix.one_mul,Matrix.mul_one]


end Marginal.Trees
end

/-! Classically choose between an attempted herald and a reserve.
The reserve is consumed whether or not the filter succeeds. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}
variable {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
    {ρ : Op (Product D)} {n m : ℕ}
    {I Z' : Type} [Fintype I] [DecidableEq I] [Fintype Z'] [DecidableEq Z']
    {σ : Op X} {τ : Op Y}


def cutSecond (ρ : Op (X × Y)) : Op X :=
  Matrix.of (fun x y => ∑ z, ρ (x,z) (y,z))

lemma cutSecond_value (ρ : Op X) (σ : Op Y) :
    cutSecond (ρ ⊗ₖ σ) = Matrix.trace σ • ρ := by
  ext x y
  simp [cutSecond,Matrix.trace,Finset.sum_mul,Finset.mul_sum,mul_comm]

lemma Performs.cut [Nonempty X] [Nonempty Y] (P : Layout L X) (Q : Layout L Y) :
    Performs (P.pair Q) P cutSecond := by
  let e : X × Unit ≃ X := ⟨Prod.fst,fun x => (x,()),fun _ => rfl,fun _ => rfl⟩
  have h : LocalPermutation (P.pair (scalar L)) P e := by
    intro l x y
    rw [pair_agree];exact and_iff_left (show (scalar L).account l x.2 = (scalar L).account l y.2 from rfl)
  exact ((Performs.clearIt Q).pass P).thenDo h.doIt

def selectFirst (b : Bool) (ρ : Op (Y × Y)) :=
  if b then cutSecond ρ else cutSecond (relabel (Equiv.prodComm Y Y) ρ)

theorem attempt [Nonempty Y] (R : Round P.R Q.R)
    (a : Sys R.labels) (hσ : State σ) (hτ : State τ) :
    Makes (P.pair Q) (σ ⊗ₖ τ) Q
      (substate (kernelAt P Q R a) σ + (1 - prob (substate (kernelAt P Q R a) σ) 1) • τ) := by
  let K := kernelAt P Q R
  let M := fun i => substate (K i) σ
  have p : ∑ i,prob (M i) 1=1 := by
    rw [← prob_sum]
    change prob (action K σ) 1 = 1
    rw [adjoint_response,response]
    simp only [K,Matrix.mul_one,one_sum,hσ.2]
  let F := fun i => selectFirst (Y:=Y) (decide (i=a))
  have hf : ∀ i, Performs (Q.pair Q) Q (F i) := by
    intro i
    by_cases e : i=a
    · simp only [F,e,decide_true]; exact Performs.cut Q Q
    simp only [F,decide_eq_false e]
    exact (Performs.switch Q Q).thenDo (Performs.cut Q Q)
  have hp := Makes.respond R Q F hf σ τ
  have eq : (∑ i,F i (M i ⊗ₖ τ)) = M a + (1-prob (M a) 1) • τ := by
    rw [← add_sum_erase _ _ (mem_univ a)]
    have e : F a (M a ⊗ₖ τ) = M a := by
      simp [F,selectFirst,cutSecond_value,trace_re hτ]
    rw [e]
    have u : 1-prob (M a) 1 = ∑ i ∈ univ.erase a,prob (M i) 1 := by
      rw [← add_sum_erase _ _ (mem_univ a)] at p
      linarith
    rw [u,Finset.sum_smul]
    congr 1
    apply sum_congr rfl
    intro i hi
    have g : 0 ≤ M i := (hσ.1.posSemidef.mul_mul_conjTranspose_same _).nonneg
    have v := prob_real g (show (0:Op Y) ≤ 1 by exact zero_le_one)
    rw [Matrix.mul_one] at v
    have ne := (mem_erase.mp hi).1
    simp only [F,decide_eq_false ne,selectFirst,Bool.false_eq_true,ite_false,
      switch_tensor,cutSecond_value,← v]
    ext x y;simp [Complex.real_smul]
  rw [eq] at hp
  exact hp


end Marginal.Trees
end

/-! Completion of simultaneous local contraction filters, including
the spectator rows. Public success means that every laboratory
reports its designated outcome. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}
variable {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
    {ρ : Op (Product D)} {n m : ℕ}
    {I Z' : Type} [Fintype I] [DecidableEq I] [Fintype Z'] [DecidableEq Z']
    {σ : Op X} {τ : Op Y}


def completeAt (x : Y) (M : Matrix Y X ℂ) : Option X → Matrix Y X ℂ
  | none => M
  | some j => Matrix.of fun y u => if y=x then (CFC.sqrt (1 - Mᴴ*M : Op X) : Op X) j u else 0

lemma completion (x : Y) (M : Matrix Y X ℂ) (hM : Mᴴ*M ≤ 1) :
    ∑ i,(completeAt x M i)ᴴ * completeAt x M i = 1 := by
  let B := CFC.sqrt (1 - Mᴴ*M)
  have he : Bᴴ = B := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have e : ∑ j,(completeAt x M (some j))ᴴ * completeAt x M (some j) = Bᴴ * B := by
    ext a b
    simp [Matrix.sum_apply,completeAt,Matrix.mul_apply,ite_mul,mul_ite,B,apply_ite (starRingEnd ℂ)]
  rw [Fintype.sum_option,e,he]
  change Mᴴ*M + B*B = 1
  rw [show B*B = 1 - Mᴴ*M by exact CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hM),add_sub_cancel]

def raw (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] :
    Layout L (Product D) := ⟨⟨D⟩,Equiv.refl _⟩

def bipart (i j : L) := (singleLab i Bool).pair (singleLab j Bool)

def takeBit (i j l : L) (t : (bipart i j).R.dim l) :=
  if h : l=i then t.1 h else if h : l=j then t.2 h else false

lemma bit_unique {i j : L} (e : i≠j) (l : L) : Function.Injective (takeBit i j l) := by
  intro a b h
  refine Prod.ext (funext (fun q => ?_)) (funext (fun q => ?_))
  · simpa [takeBit,q] using h
  · have g : l≠i := fun r => e (r.symm.trans q)
    unfold takeBit at h
    rw [dif_neg g,dif_neg g,dif_pos q,dif_pos q] at h
    exact h

def detector (M : Try D) (i j l : L) := select (takeBit i j l) * localOp (M l)

def tryAll (M : Try D) {i j : L} (e : i≠j) : Round (raw D).R (bipart i j).R where
  labels := ⟨fun l => Option (D l)⟩
  M l := completeAt ((bipart i j).account l (false,false)) (detector M i j l)
  tp l := completion _ _ (compose_bound (contraction _) (select_le (bit_unique e l)))

lemma sweep (M : Try D) {i j : L} (e : i≠j) :
    kernelAt (raw D) (bipart i j) (tryAll M e) (fun _ => none) = kernel M i j := by
  ext x y
  change (∏ l, detector M i j l ((bipart i j).account l x) (y l)) = _
  rw [kernel,Matrix.mul_apply]
  have u (l : L) : takeBit i j l ((bipart i j).account l x) = focus i j x l := by
    by_cases a : l=i
    · rw [takeBit,dif_pos a,focus,if_pos a];rfl
    by_cases b : l=j
    · rw [takeBit,dif_neg a,dif_pos b,focus,if_neg a,if_pos b];rfl
    rw [takeBit,dif_neg a,dif_neg b,focus,if_neg a,if_neg b]
  simp [detector,select,Matrix.mul_apply,u,ite_mul,herald,tensor]


end Marginal.Trees
end

/-! Realization of the finite repeated-attempt formula from independent
source inputs, using neither postselection nor pre-shared randomness. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}
variable {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
    {ρ : Op (Product D)} {n m : ℕ}
    {I Z' : Type} [Fintype I] [DecidableEq I] [Fintype Z'] [DecidableEq Z']
    {σ : Op X} {τ : Op Y}


lemma free_state (Q : Layout L Y) (y : Y) :
    Spends ρ 0 Q (Matrix.single y y 1) := by
  have h : Makes (memory id D (Fin 0)) (copies (Fin 0) ρ)
      (localArray D (Fin 0)) (copies (Fin 0) ρ) :=
    Makes.coincide (fun i a b => (array_eq _ i a b).symm)
  let e := fun _ : Fin 0 → Product D => y
  have g : Function.Injective e := fun _ _ _ => Subsingleton.elim _ _
  have u := Performs.localEmbedding (localArray D (Fin 0)) Q e g
    (fun i _ => Q.account i y)
    (fun _ _ _ _ => funext fun i => Fin.elim0 i) (fun _ _ => rfl)
  refine h.trans ⟨_,u,?_⟩
  rw [Wire.embed,single_run]
  ext a b
  simp [copies,tensor,substate,Matrix.mul_apply,wire_apply,Matrix.single_apply,e,ite_and]
  split_ifs <;> first | rfl | grind

lemma heralded {R : L → Type} [∀ i,Fintype (R i)] [∀ i,DecidableEq (R i)]
    [∀ i,Nonempty (R i)] {ω : Op (Product R)} (hρ : State ρ)
    (h : Spends ω n (distributed id D) ρ)
    {i j : L} (e : i≠j) (M : Try D) (t : ℕ) :
    Spends ω (t*n) (bipart i j) (restart (substate (kernel M i j) ρ) t) := by
  have g : Spends ω n (raw D) ρ := by
    apply h.follow
    apply Makes.coincide
    intro l x y
    rw [distributed_agree]
    change (∀ k,l=k → x k=y k) ↔ x l=y l
    exact ⟨fun q => q _ rfl,fun w k r => r ▸ w⟩
  have c : (kernel M i j)ᴴ * kernel M i j ≤ 1 := by
    rw [← sweep M e]
    rw [← one_sum (tryAll M e)]
    apply single_le_sum (fun b _ => (posSemidef_conjTranspose_mul_self
      (kernelAt (raw D) (bipart i j) (tryAll M e) b)).nonneg) (mem_univ _)
  induction t with
  | zero =>
    rw [Nat.zero_mul,restart]
    exact free_state _ _
  | succ t ih =>
    rw [Nat.succ_mul,Nat.add_comm,restart]
    have p := attempt (P:=raw D) (Q:=bipart i j) (tryAll M e) (fun _ => none)
      hρ (restart_state _ (substate_nonneg hρ (kernel M i j)) (substate_bound hρ c) t)
    rw [sweep] at p
    exact (g.pair ih).follow p


end Marginal.Trees
end

/-! Successive local readouts with a public result-dependent final
correction. The formula applies also to correlated bipartite inputs. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

open Marginal.Hash
variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}


lemma second_read (K : Matrix Y X ℂ) (ρ : Op (U × X)) :
    relabel (Equiv.prodComm U Y) (substate (K ⊗ₖ (1:Op U)) (relabel (Equiv.prodComm X U) ρ))
      = substate ((1:Op U) ⊗ₖ K) ρ := by
  have e : K ⊗ₖ (1:Op U) = ((1:Op U) ⊗ₖ K).submatrix (Equiv.prodComm Y U) (Equiv.prodComm X U) := by
    ext a b
    rw [submatrix_apply,kronecker_apply,kronecker_apply,mul_comm];rfl
  rw [e]
  have g := chart_substate (Equiv.prodComm U X) (Equiv.prodComm U Y) ((1:Op U) ⊗ₖ K) ρ
  exact (congrArg (relabel (Equiv.prodComm U Y)) g).trans (relabel_cancel _ _)

theorem Performs.adaptRight (j : L) (G : Step X Y) (T : Layout L U)
    (M : G.B → Op (U × Y) → Op V)
    (h : ∀ b, Performs (T.pair (singleLab j Y)) J (M b)) [Nonempty U] [Nonempty X] [Nonempty Y] :
    Performs (T.pair (singleLab j X)) J
      (fun ρ => ∑ b,M b (substate ((1:Op U) ⊗ₖ G.K b) ρ)) := by
  let F := fun b => M b ∘ relabel (Equiv.prodComm U Y)
  have u := (Performs.switch T (singleLab j X)).thenDo (Performs.adaptive j G T (J:=J)
    F (fun b => (Performs.switch (singleLab j Y) T).thenDo (h b)))
  simpa only [Function.comp_def,cascade,F,second_read] using u

def bilateral (F : Step X Y) (G : Step U V) (M : F.B → G.B → Op (Y × V) → Op W) :=
  fun ρ => ∑ a, ∑ b, M a b (substate (F.K a ⊗ₖ G.K b) ρ)

theorem Performs.bilateralRead {R : Layout L W} (i j : L) (F : Step X Y) (G : Step U V)
    (M : F.B → G.B → Op (Y × V) → Op W)
    (h : ∀ a b, Performs ((singleLab i Y).pair (singleLab j V)) R (M a b))
    [Nonempty Y] [Nonempty U] [Nonempty V] :
    Performs ((singleLab i X).pair (singleLab j U)) R (bilateral F G M) := by
  let D := fun a ρ => ∑ b, M a b (substate ((1:Op Y) ⊗ₖ G.K b) ρ)
  have u := Performs.adaptive i F (singleLab j U) (J:=R) D
    (fun a => Performs.adaptRight j G _ (M a) (h a))
  unfold cascade at u
  unfold bilateral
  simpa only [D,substate_mul,← mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul] using u

lemma Performs.product_gate (i j : L) (M : Matrix Y X ℂ) (N : Matrix V U ℂ)
    (h : Mᴴ*M=1) (g : Nᴴ*N=1) [Nonempty Y] [Nonempty U] [Nonempty V] :
    Performs ((singleLab i X).pair (singleLab j U)) ((singleLab i Y).pair (singleLab j V))
      (substate (M ⊗ₖ N)) := by
  let H := (singleLab i Y).pair (singleLab j V)
  have q := Performs.bilateralRead (R:=H) i j (single M h) (single N g) (fun _ _ => id)
    (fun _ _ => Performs.idle _)
  have he : bilateral (single M h) (single N g) (fun _ _ => id) = substate (M ⊗ₖ N) := by
    funext ρ
    change (∑ _ : Unit, ∑ _ : Unit, substate (M ⊗ₖ N) ρ) = _
    rw [Fintype.sum_unique,Fintype.sum_unique]
  exact he ▸ q



end Marginal.Trees
end

/-! Bilateral twirling is shared classical randomness, implemented by
one party's local fair coins and the two parties' controlled gates. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

open Marginal.Hash
variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}


lemma Performs.binary (i : L) [Nonempty X] {F : Op X → Op X} (h : Performs P P F) :
    Performs P P (fun ρ => (2:ℂ)⁻¹ • (ρ + F ρ)) := by
  let G : Bool → Op X → Op X := fun a => if a then id else F
  have g (b) : Performs P P (G b) := by
    cases b
    · exact h
    exact Performs.idle P
  simpa [G,Fintype.sum_bool,add_comm] using Performs.mix i G g

def pairedFlip : Two ≃ Two := ⟨Hash.flip,Hash.flip,by intro a;simp [Hash.flip],by intro a;simp [Hash.flip]⟩

lemma switch_pair (i j : L) : LocalPermutation (duplex i j) (duplex i j) pairedFlip := by
  intro k x y;simp [duplex,pairedFlip,Hash.flip]

def phaseGate : Op Bool := Matrix.diagonal fun b => sign (bit b)

lemma phase_unit : phaseGateᴴ * phaseGate = 1 := by
  ext x y
  simp [Matrix.mul_apply,phaseGate,Matrix.diagonal_apply,Matrix.one_apply,ite_mul,mul_ite,eq_comm]
  split <;> simp_all

lemma phase_apply (ρ : Op Two) (x y : Two) :
    substate (phaseGate ⊗ₖ phaseGate) ρ x y =
      (sign (bit x.1)*sign (bit x.2))*ρ x y*(sign (bit y.1)*sign (bit y.2)) := by
  have e : phaseGate ⊗ₖ phaseGate =
      Matrix.diagonal (fun a : Two => sign (bit a.1)*sign (bit a.2)) := by
    ext a b
    simp [phaseGate,Matrix.diagonal_apply,Prod.ext_iff,ite_and,ite_mul,mul_ite]
    split_ifs <;> rfl
  rw [e,substate]
  simp [Matrix.mul_apply,Matrix.diagonal_apply,ite_mul,mul_ite]

theorem twirl_local (i j : L) : Performs (duplex i j) (duplex i j) twirl := by
  let F := relabel pairedFlip.symm
  let G := substate (phaseGate ⊗ₖ phaseGate)
  have h : Performs (duplex i j) (duplex i j) F := (switch_pair i j).doIt
  have g : Performs (duplex i j) (duplex i j) G :=
    Performs.product_gate i j phaseGate phaseGate phase_unit phase_unit
  have a := (Performs.binary i h).thenDo (Performs.binary i g)
  have e : (fun ρ => (2:ℂ)⁻¹ • (ρ+G ρ)) ∘ (fun ρ => (2:ℂ)⁻¹ • (ρ+F ρ)) = twirl := by
    funext ρ
    ext x y
    let ξ := (2:ℂ)⁻¹ • (ρ+F ρ)
    have eq : ξ x y = (ρ x y + ρ (Hash.flip x) (Hash.flip y))/2 := by
      change (2:ℂ)⁻¹ * (ρ x y + ρ (Hash.flip x) (Hash.flip y)) = _
      ring
    change (2:ℂ)⁻¹ * (ξ x y + G ξ x y) =
      if parity x = parity y then (ρ x y + ρ (Hash.flip x) (Hash.flip y))/2 else 0
    dsimp only [G]
    rw [← eq,phase_flip,phase_apply]
    ring
  exact e ▸ a


end Marginal.Trees
end

/-! Bilateral hashing is a pair of local invertible binary gates,
syndrome measurement in the standard and Fourier bases, and local
corrections controlled by the two classical records. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

open Marginal.Hash
variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}

variable {I : Type} [Fintype I] [DecidableEq I]


def unfoldCode (C : Code I) : Word I × Pair I ≃ Word (Raw I) where
  toFun t := undo C.F C.G (triple t.1 t.2.1 t.2.2)
  invFun x := (left (left (localMap C.F C.G x)),right (left (localMap C.F C.G x)),
    right (localMap C.F C.G x))
  left_inv t := by simp [triple,localMap_undo]
  right_inv x := by simp [triple,undo_localMap]

def inspectCode (C : Code I) (a : Pair I) : Matrix (Word I) (Word (Raw I)) ℂ :=
  Matrix.of fun t w =>
    let z := (unfoldCode C).symm w
    if t=z.1 ∧ a.1=z.2.2 then Wire.factor (Word I) * sign (z.2.1 ⬝ᵥ a.2) else 0

lemma inspectCode_entry (C : Code I) (s h x t u r : Word I) :
    inspectCode C (s,h) x (unfoldCode C (t,u,r)) =
    if x=t ∧ s=r then Wire.factor (Word I) * sign (u ⬝ᵥ h) else 0 := by
  simp [inspectCode]

lemma inspect_sum (u v : Word I) :
    ∑ h, star (Wire.factor (Word I) * sign (u ⬝ᵥ h)) *
      (Wire.factor (Word I) * sign (v ⬝ᵥ h)) = if u=v then 1 else 0 := by
  have he (h : Word I) : star (Wire.factor (Word I) * sign (u ⬝ᵥ h)) *
      (Wire.factor (Word I) * sign (v ⬝ᵥ h)) =
      (Fintype.card (Word I):ℂ)⁻¹ * (sign (h ⬝ᵥ u) * sign (h ⬝ᵥ v)) := by
    rw [star_mul,sign_star,dotProduct_comm u,dotProduct_comm v,← factor_sq];ring
  simp_rw [he]
  rw [← Finset.mul_sum,walsh_orthogonal]
  have hp : (Fintype.card (Word I):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  split <;> simp [hp]

lemma inspect_local (C : Code I) :
    ∑ a,(inspectCode C a)ᴴ * inspectCode C a = 1 := by
  ext w z
  obtain ⟨⟨x,u,s⟩,rfl⟩ := (unfoldCode C).surjective w
  obtain ⟨⟨y,v,t⟩,rfl⟩ := (unfoldCode C).surjective z
  rw [Matrix.sum_apply,Fintype.sum_prod_type,Matrix.one_apply]
  simp only [(unfoldCode C).injective.eq_iff]
  have he (k h : Word I) :
      ((inspectCode C (k,h))ᴴ * inspectCode C (k,h))
        (unfoldCode C (x,u,s)) (unfoldCode C (y,v,t)) =
      if k=s then if s=t then if x=y then
        star (Wire.factor (Word I) * sign (u ⬝ᵥ h)) *
          (Wire.factor (Word I) * sign (v ⬝ᵥ h)) else 0 else 0 else 0 := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,inspectCode_entry,ite_and]
    by_cases g : k=s
    · subst k
      by_cases z : x=y
      · subst y
        simp [ite_mul,mul_ite,apply_ite (starRingEnd ℂ)]
        rw [show (starRingEnd ℂ) (sign (u ⬝ᵥ h)) = sign (u ⬝ᵥ h) from sign_star _]
      simp [z,Ne.symm z,ite_mul,mul_ite,apply_ite (starRingEnd ℂ)]
    simp [g]
  simp_rw [he]
  by_cases h : s=t
  · subst t
    by_cases g : x=y
    · subst y;simp;simpa using inspect_sum u v
    simp [g]
  simp [h]

def codeStep (C : Code I) : Step (Word (Raw I)) (Word I) where
  B := Pair I
  K := inspectCode C
  tp := inspect_local C


end Marginal.Trees
end

/-! The public Pauli corrections and the exact coherent row formula. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

open Marginal.Hash
variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}

variable {I : Type} [Fintype I] [DecidableEq I]


def fixCode (C : Code I) (r : Record I) :=
  pauli 0 (C.phase (r.1.2+r.2.2)) ⊗ₖ pauli (C.bit (r.1.1+r.2.1)) 0

def pairTest (C : Code I) (r : Record I) :=
  fixCode C r * (inspectCode C r.1 ⊗ₖ inspectCode C r.2)

lemma fixCode_entry (C : Code I) (r : Record I) (a b : Pair I) :
    fixCode C r a b =
      if b = (a.1,a.2+C.bit (r.1.1+r.2.1)) then sign (a.1 ⬝ᵥ C.phase (r.1.2+r.2.2)) else 0 := by
  let q := C.bit (r.1.1+r.2.1)
  have he : a.2=b.2+q ↔ b.2=a.2+q := by rw [xor_test,xor_test,add_comm]
  change (pauli 0 _ ⊗ₖ pauli q 0) a b = if b=(a.1,a.2+q) then _ else _
  rw [kronecker_apply,pauli,pauli,of_apply,of_apply,ket,ket]
  simp only [he]
  by_cases e : b.1=a.1
  · by_cases g : b.2=a.2+q <;> simp [Prod.ext_iff,e,g]
  simp [Prod.ext_iff,e,Ne.symm e]

lemma pairTest_entry (C : Code I) (r : Record I) (a : Pair I) (z : Pair (Raw I)) :
    pairTest C r a z = sign (a.1 ⬝ᵥ C.phase (r.1.2+r.2.2)) *
      (inspectCode C r.1 a.1 z.1 * inspectCode C r.2 (a.2+C.bit (r.1.1+r.2.1)) z.2) := by
  rw [pairTest,Matrix.mul_apply]
  simp only [fixCode_entry,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,kronecker_apply]
  rfl

lemma inspect_read (C : Code I) (a : Pair I) (x : Word I) (f : Word (Raw I) → ℂ) :
    ∑ z, inspectCode C a x z * f z = ∑ u,
      Wire.factor (Word I) * sign (u ⬝ᵥ a.2) * f (unfoldCode C (x,u,a.1)) := by
  obtain ⟨s,h⟩ := a
  rw [← Equiv.sum_comp (unfoldCode C),Fintype.sum_prod_type]
  rw [sum_eq_single x]
  · simp [Pair,Fintype.sum_prod_type,inspectCode_entry,ite_mul]
  · intro v _ hv
    simp [Pair,Fintype.sum_prod_type,inspectCode_entry,Ne.symm hv]
  simp

lemma row_read (C : Code I) (r : Record I) (a : Pair I) (f : Pair (Raw I) → ℂ) :
    ∑ z,pairTest C r a z * f z = ∑ e,(Fintype.card (Word I) : ℂ)⁻¹ *
      character C r a e * f (Hash.address C r a e) := by
  let q := C.bit (r.1.1+r.2.1)
  let p := sign (a.1 ⬝ᵥ C.phase (r.1.2+r.2.2))
  have g (z w : Word (Raw I)) : pairTest C r a (z,w) * f (z,w) =
      p * (inspectCode C r.1 a.1 z * (inspectCode C r.2 (a.2+q) w * f (z,w))) := by
    rw [pairTest_entry];dsimp only [p,q];ring
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp_rw [g,← Finset.mul_sum,inspect_read]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  rw [← factor_sq,factor_self]
  dsimp [p,q,character,Hash.address,unfoldCode]
  ring


end Marginal.Trees
end

/-! The two physical measurements and their public corrections realize
the same normalized retained state as the code analysis, pointwise. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire
variable {L : Type} [Fintype L] [DecidableEq L]
variable {A B C Z : Regs L}
variable {X Y U V W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

open Marginal.Hash
variable {P : Layout L X} {Q : Layout L Y} {T : Layout L U} {J : Layout L V}

variable {I : Type} [Fintype I] [DecidableEq I]


lemma col_read (C : Code I) (r : Record I) (a : Pair I) (f : Pair (Raw I) → ℂ) :
    ∑ z,f z * star (pairTest C r a z) = ∑ e,f (Hash.address C r a e) *
      star ((Fintype.card (Word I) : ℂ)⁻¹ * character C r a e) := by
  have q := congrArg star (row_read C r a (fun z => star (f z)))
  simpa only [star_sum,star_mul,star_star] using q

lemma overall_entry (C : Code I) (r : Record I) (a b : Pair I)
    (ρ : Table (Pair (Raw I))) :
    substate (pairTest C r) (Matrix.of ρ) a b =
      ((Fintype.card (Word I) : ℂ)^2)⁻¹ * applyRecord C r ρ a b := by
  rw [substate,Matrix.mul_assoc,Matrix.mul_apply,row_read]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,col_read,
    applyRecord,lift,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [star_mul,← inv_pow]
  simp only [star_inv₀,star_natCast]
  ring

def bilateralCode (C : Code I) := bilateral (codeStep C) (codeStep C)
  (fun x y => substate (fixCode C (x,y)))

lemma local_code (i j : L) (C : Code I) :
    Performs (ends i j (Raw I)) (ends i j I) (bilateralCode C) := by
  apply Performs.bilateralRead
  intro x y
  exact Performs.product_gate i j _ _ (pauli_unit _ _) (pauli_unit _ _)

lemma code_exact (C : Code I) (ρ : Table (Pair (Raw I))) :
    bilateralCode C (Matrix.of ρ) = Matrix.of (process C ρ) := by
  ext a b
  change (∑ x : Pair I,∑ y : Pair I,
      substate (fixCode C (x,y)) (substate (inspectCode C x ⊗ₖ inspectCode C y) (Matrix.of ρ))) a b = _
  simp only [substate_mul]
  change (∑ x : Pair I,∑ y : Pair I,substate (pairTest C (x,y)) (Matrix.of ρ)) a b = _
  simp only [Matrix.sum_apply,overall_entry,Matrix.of_apply,process,
    LinearMap.smul_apply,LinearMap.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]

lemma Spins {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Nonempty (D i)] {ρ : Op (Product D)} {n : ℕ} {σ : Op Two}
    {i j : L} (h : Spends ρ n (duplex i j) σ) (C : Code I) :
    Spends ρ (Fintype.card (Raw I)*n) (ends i j I) (distill C σ) := by
  have e := h.follow (Q:=duplex i j) ⟨_,twirl_local i j,rfl⟩
  have k := e.series (Raw I)
  have g : Spends ρ (Fintype.card (Raw I)*n) (ends i j (Raw I))
      (Matrix.of (rawInput σ)) :=
    k.follow ⟨_,(positions_local i j (Raw I)).back.doIt,rfl⟩
  exact g.follow ⟨_,local_code i j C,code_exact _ _⟩


end Marginal.Trees
end

/-! All Bell pairs are made by consuming disjoint copies of the
original state, including the unheralded and miscorrected branches.
No auxiliary resource is supplied. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire Marginal.Hash
variable {L : Type} [Fintype L] [DecidableEq L]
  {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {U : L → Type} [∀ i,Fintype (U i)] [∀ i,DecidableEq (U i)]
  {v : Product D → ℂ} {ρ : Op (Product U)} {r : ℝ}

variable [∀ i,Zero (D i)] [∀ i,Nonempty (U i)] (T : Recipe (native ρ D) v)

theorem stock_cost : Spends ρ (T.B.spend T.k) T.racks T.input := by
  have block (a : Link v) :
      Spends ρ (T.B.R*T.B.seed.n) (duplex a.val.1 a.val.2) (T.B.pre a) :=
    heralded (marginal_state T.B.i T.B.seed.state) (Spends.site T.B.seed.available T.B.i)
      a.property.1 (T.B.M a) T.B.R
  let K := Raw T.Bits
  have raw_count : Fintype.card K = 96*T.k := by
    simp only [K,Raw,Aux,Recipe.Bits,Fintype.card_sum,Fintype.card_fin]
    omega
  have q := Spends.batch (ρ:=ρ) (I:=Link v)
    (fun a => ends a.val.1 a.val.2 T.Bits)
    (fun a => distill T.C (T.B.pre a))
    (fun a => Spins (block a) T.C)
  rw [Plant.spend,← raw_count]
  simp only [Nat.mul_assoc]
  exact q

theorem native_output (C : T.Script) :
    native ρ D T.Sites T.cost (T.produce C) := by
  have b := Spends.bulk (Z':=Fin T.repeats) (distributed id D)
    ((exact_native T.bulk.ρ).mp T.bulk.available)
  rw [Fintype.card_fin] at b
  apply (exact_native _).mpr
  obtain ⟨G,hG,h⟩ := Recipe.decode_tree T C
  exact (b.pair (stock_cost T)).follow ⟨G,hG,h⟩



end Marginal.Trees
end

/-! Marginal production of a pure target implies joint production
at the same asymptotic rate by unassisted finite LOCC. Every output
quantity is the actual state after summing the entire transcript. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire Marginal.Hash
variable {L : Type} [Fintype L] [DecidableEq L]
  {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {U : L → Type} [∀ i,Fintype (U i)] [∀ i,DecidableEq (U i)]
  {v : Product D → ℂ} {ρ : Op (Product U)} {r : ℝ}


theorem pure_target_production (hρ : State ρ) (hv : UnitVec v)
    (h : defectRate (native ρ D) v r) (ε η : ℝ)
    (he : 0 < ε) (hη : 0 < η) (N : ℕ) :
    ∃ z : Run (native ρ D), N ≤ z.n ∧ N ≤ Fintype.card z.A ∧
      (r-η)*z.n < Fintype.card z.A ∧ close z.ρ (pure (repeated z.A v)) ε := by
  classical
  have hU : Nonempty (Product U) := by
    by_contra! e
    have u := trace_re hρ
    simp [Matrix.trace] at u
  have hD : Nonempty (Product D) := by
    by_contra! e
    simp [UnitVec] at hv
  letI : ∀ i, Nonempty (U i) := fun i => ⟨hU.some i⟩
  letI : ∀ i, Zero (D i) := fun i => ⟨hD.some i⟩
  obtain ⟨T,C,hn,hm,hr,hs,hf⟩ := finite_joint hv h ε η he hη N
  letI : NeZero T.repeats := ⟨T.positive.ne'⟩
  exact ⟨⟨T.Sites,T.cost,T.cost_pos,T.produce C,hs,native_output T C⟩,hn,hm,hr,hf⟩

/-- Equality for arbitrary mixed input, arbitrary pure multipartite
target, finite-dimensional local systems, arbitrary approximation
accuracy and arbitrary real rate. No connectivity, randomness,
catalyst, assistance, entanglement gap or source coding assumptions. -/
theorem pure_target_rates (hρ : State ρ) (hv : UnitVec v) (r : ℝ) :
    (averageRate (native ρ D) v r ↔ jointRate (native ρ D) v r) ∧
    (marginalRate (native ρ D) v r ↔ jointRate (native ρ D) v r) ∧
    (defectRate (native ρ D) v r ↔ jointRate (native ρ D) v r) := by
  have a : defectRate (native ρ D) v r → jointRate (native ρ D) v r := by
    intro h ε he η hη
    obtain ⟨z,_,_,hz,hf⟩ := pure_target_production hρ hv h ε η he hη 1
    exact ⟨z,hz,hf⟩
  have b : averageRate (native ρ D) v r → defectRate (native ρ D) v r := average_defect hv
  have c : marginalRate (native ρ D) v r → averageRate (native ρ D) v r := marginal_average
  have d : jointRate (native ρ D) v r → marginalRate (native ρ D) v r := joint_marginal hv
  exact ⟨⟨a ∘ b,c ∘ d⟩,⟨a ∘ b ∘ c,d⟩,⟨a,b ∘ c ∘ d⟩⟩



end Marginal.Trees
end

/-! Padding a fixed-ratio family by unused source registers yields
the all-length formulation, with no speed-of-convergence requirement. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Trees
open Marginal.Seed Marginal.Wire Marginal.Hash
variable {L : Type} [Fintype L] [DecidableEq L]
  {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {U : L → Type} [∀ i,Fintype (U i)] [∀ i,DecidableEq (U i)]
  {v : Product D → ℂ} {ρ : Op (Product U)} {r : ℝ}

lemma native_pad [∀ i,Nonempty (D i)] [∀ i,Nonempty (U i)] {n m : ℕ}
    {I : Type} [Fintype I] [DecidableEq I] {σ : Op (I → Product D)}
    (hρ : State ρ) (hn : n ≤ m) (h : native ρ D I n σ) : native ρ D I m σ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [exact_native] at h ⊢
  obtain ⟨G, hg, g⟩ := Performs.dropRight (memory id U (Fin n)) (memory id U (Fin k))
  have e : Makes ((memory id U (Fin n)).pair (memory id U (Fin k)))
      (copies (Fin n) ρ ⊗ₖ copies (Fin k) ρ)
      (memory id U (Fin n)) (copies (Fin n) ρ) :=
    ⟨G,hg,g _ _ (tensor_state (D:=fun _ : Fin k => Product U) (fun _ => ρ) (fun _ => hρ))⟩
  exact (change_order (ρ:=ρ) (finSumFinEquiv (m:=n) (n:=k)).symm).trans
    (split_copies.trans (e.trans h))

def allJointRate (S : Source (Product D)) (v : Product D → ℂ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ η : ℝ, 0<η → ∃ N : ℕ, ∀ n ≥ N, ∃ z : Run S,
    z.n=n ∧ (r-η)*n < Fintype.card z.A ∧ close z.ρ (pure (repeated z.A v)) ε

theorem pure_target_all_lengths (hρ : State ρ) (hv : UnitVec v) (r : ℝ) :
    defectRate (native ρ D) v r ↔ allJointRate (native ρ D) v r := by
  classical
  have hU : Nonempty (Product U) := by
    by_contra! e
    have u := trace_re hρ
    simp [Matrix.trace] at u
  have hD : Nonempty (Product D) := by
    by_contra! e
    simp [UnitVec] at hv
  letI : ∀ i, Nonempty (U i) := fun i => ⟨hU.some i⟩
  letI : ∀ i, Zero (D i) := fun i => ⟨hD.some i⟩
  constructor
  · intro h ε he η hη
    obtain ⟨u,k₀,hu,_,g⟩ := compile_linear hv h ε (η/2) he (by positivity)
    obtain ⟨N,hN⟩ := round_for_large r η hη u k₀ hu
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨hk,hc,hr⟩ := hN n hn
    obtain ⟨T,ht,hs,_,_,ht'⟩ := g (n/u) hk
    rw [← ht] at hc hr
    obtain ⟨C,hC⟩ := T.script_exists
    have hi := native_pad hρ hc (native_output T C)
    have hn' := T.cost_pos.trans_le hc
    letI : NeZero T.repeats := ⟨T.positive.ne'⟩
    exact ⟨⟨T.Sites,n,hn',T.produce C,T.delivery C,hi⟩,rfl,
      hr.trans_lt hs,T.accurate (T.guarantee hv ht') hC⟩
  intro h
  apply (pure_target_rates hρ hv r).2.2.mpr
  intro ε he η hη
  obtain ⟨N,hN⟩ := h ε he η hη
  obtain ⟨z,hz,hr,hf⟩ := hN N le_rfl
  exact ⟨z,by rw [hz]; exact hr,hf⟩


end Marginal.Trees
end


#check Marginal.Trees.pure_target_production
#print axioms Marginal.Trees.pure_target_production
#check Marginal.Trees.pure_target_rates
#print axioms Marginal.Trees.pure_target_rates
#check Marginal.Trees.pure_target_all_lengths
#print axioms Marginal.Trees.pure_target_all_lengths
