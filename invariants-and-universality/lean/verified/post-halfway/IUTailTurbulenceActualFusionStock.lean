import IUTailTurbulenceDenseCellsStock
import IUTailTurbulenceLabelledPathsStock
import IUPermutationFiniteFixStock

namespace InvariantsUniversality.MarkedFreeze.TailTurbulence
open Set Filter Function Topology TopologicalSpace MeasureTheory
open ClosedBankErgodicity
open Submeasure
open BorelCategory (sourceOrbit)
open PolishPermutation
open scoped Classical Topology
noncomputable section
universe u

local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group

variable {S : Set ℕ} {M : ExhaustionMass}
variable {Y : Type u} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction (Equiv.Perm ℕ) Y] [ContinuousSMul (Equiv.Perm ℕ) Y]

structure TailFusionCell (f : TailBits S→Y) (C : Set (TailBits S)) (y₀ : Y)
    (W : ℕ→Set (TailBits S)) (n : ℕ) where
  center : TailBits S
  perm : Equiv.Perm ℕ
  depth : ℕ
  good : center∈C
  equation : perm • y₀=f center
  depth_ge : n≤depth
  inLimitOpen : tailPrefix center depth⊆W n
  hasNext : ∀ Q : Set (TailBits S),IsOpen Q→Q.Nonempty→Q⊆tailPrefix center depth→
    ∃ y∈Q,y∈C ∧ ∃ b : Equiv.Perm ℕ,TwoPrefixEq n b perm ∧ b • y₀=f y

theorem nonmeagre_tail_permutation_orbit_fiber (hS : SingletonTailSmall M S)
    (f : TailBits S→Y) (mf : Measurable f)
    (hF : ∀ (g : TailGroup M) x,sourceOrbit (Equiv.Perm ℕ) (f x) (f (g • x))) :
    ∃ y₀ : TailBits S,¬IsMeagre {x | sourceOrbit (Equiv.Perm ℕ) (f y₀) (f x)} := by
  let : PolishSpace Bool := PolishSpace.mk
  let : MeasurableSpace (TailGroup M) := borel _
  let : BorelSpace (TailGroup M) := ⟨rfl⟩
  let : Nonempty (TailBits S) := ⟨fun _=>false⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (Finset ℕ)
  let V (i : ℕ) := fixFinite (e i)
  obtain ⟨C⟩ := motionCore_exists V mf hF
  obtain ⟨W,oW,hW⟩ := C.limit_gdelta.eq_iInter_nat
  obtain ⟨x₀,hx₀⟩ := (dense_of_mem_residual C.residual_carrier).nonempty
  let A := TailFusionCell f C.carrier (f x₀) W
  let r (n : ℕ) (a : A n) := tailPrefix a.center a.depth
  let E (n : ℕ) (a : A n) (b : A (n+1)) := TwoPrefixEq n b.perm a.perm
  have make (n : ℕ) (x : TailBits S) (hx : x∈C.carrier) (p : Equiv.Perm ℕ)
      (hp : p • f x₀=f x) {O : Set (TailBits S)} (oO : IsOpen O) (hxO : x∈O) :
      ∃ a : A n,a.center=x ∧ a.perm=p ∧ r n a⊆O := by
    let F := (Finset.range n) ∪ (Finset.range n).image p
    obtain ⟨i,hi⟩ := he F
    have hxW : x∈W n := by
      have h := C.carrier_limits hx
      rw [hW] at h
      exact mem_iInter.mp h n
    obtain ⟨U,oU,hxU,hU,hMore⟩ := dense_tail_subgroup_orbit_cells hS C i x hx (oO.inter (oW n)) ⟨hxO,hxW⟩
    obtain ⟨k,hk⟩ := exists_tailPrefix_subset x oU hxU
    let d := max n k
    have hSub : tailPrefix x d⊆U := by
      intro y hy
      apply hk
      intro j hj
      exact hy j (hj.trans_le (le_max_right _ _))
    refine ⟨{
      center := x
      perm := p
      depth := d
      good := hx
      equation := hp
      depth_ge := le_max_left _ _
      inLimitOpen := hSub.trans (hU.trans inter_subset_right)
      hasNext := ?_ },rfl,rfl,hSub.trans (hU.trans inter_subset_left)⟩
    intro Q oQ nQ hQU
    obtain ⟨y,hy,hyC,g,hg⟩ := hMore Q oQ nQ (hQU.trans hSub)
    have hFix : g.val∈fixFinite F := by
      rw [←hi]
      exact g.property
    have hT : TwoPrefixEq n (g.val*p) p :=
      fixFinite_preserves_corrected_prefix (n:=n) p ⟨g.val,hFix⟩
    refine ⟨y,hy,hyC,g.val*p,hT,?_⟩
    change g.val • f x=f y at hg
    rw [mul_smul,hp,hg]
  obtain ⟨a₀,_,_,_⟩ := make 0 x₀ hx₀ 1 (one_smul _ _) isOpen_univ (mem_univ _)
  have hStep (n : ℕ) (a : A n) (U : Set (TailBits S)) (oU : IsOpen U) (nU : U.Nonempty)
      (hU : U⊆r n a) : ∃ b : A (n+1),E n a b ∧ r (n+1) b⊆U := by
    obtain ⟨y,hy,hyC,q,hq,hqy⟩ := a.hasNext U oU nU hU
    obtain ⟨b,_,hb,hregion⟩ := make (n+1) y hyC q hqy oU hy
    refine ⟨b,?_ ,hregion⟩
    change TwoPrefixEq n b.perm a.perm
    rwa [hb]
  obtain ⟨Q,hQ,hChain⟩ := nonmeagre_compatible_labelled_paths A r E
    (fun n a=>tailPrefix_isOpen a.center a.depth) (fun n a=>⟨a.center,tailPrefix_self a.center a.depth⟩)
    hStep a₀
  refine ⟨x₀,fun h=>hQ (h.mono (fun x hx=>?_))⟩
  obtain ⟨a,_,ha,hE⟩ := hChain x hx
  have hxLimit : x∈C.limitDomain := by
    rw [hW]
    exact mem_iInter.mpr (fun n=>(a n).inLimitOpen (ha n))
  have hCenter : Tendsto (fun n=>(a n).center) atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply (tendsto_const_nhds (x:=x j)).congr'
    refine eventually_atTop.mpr ⟨j.val+1,fun n hn=>?_⟩
    exact ha n j ((Nat.lt_succ_self j.val).trans_le (hn.trans (a n).depth_ge))
  have hMaps : Tendsto (fun n=>f (a n).center) atTop (𝓝 (f x)) := by
    have hwithin : Tendsto (fun n=>(a n).center) atTop (𝓝[C.limitDomain] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hCenter,Eventually.of_forall
        (fun n=>C.carrier_limits (a n).good)⟩
    exact (show Tendsto f (𝓝[C.limitDomain] x) (𝓝 (f x)) from C.limit_continuous x hxLimit).comp hwithin
  obtain ⟨q,hq⟩ := exact_two_prefix_chain_converges (fun n=>(a n).perm) hE
  have hAct : Tendsto (fun n=>f (a n).center) atTop (𝓝 (q • f x₀)) := by
    have hct : Tendsto (fun p : Equiv.Perm ℕ=>p • f x₀) (𝓝 q) (𝓝 (q • f x₀)) :=
      (continuous_id.smul continuous_const : Continuous (fun p : Equiv.Perm ℕ=>p • f x₀)).continuousAt
    exact (hct.comp hq).congr' (Eventually.of_forall (fun n=>(a n).equation))
  exact ⟨q,tendsto_nhds_unique hAct hMaps⟩

end
end InvariantsUniversality.MarkedFreeze.TailTurbulence

#print axioms InvariantsUniversality.MarkedFreeze.TailTurbulence.nonmeagre_tail_permutation_orbit_fiber
