import IUPrintedBorelHostDiagonalStock
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.Lemmas

open Set Function Filter TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section

def hostTapePad {n : ℕ} (p : Fin n→Bool) (j : ℕ) : Bool :=
  if h : j<n then p ⟨j,h⟩ else false

theorem hostTapePrefixPair_open (l : ℕ) {s : FairTape→FairTape} (hs : Continuous s) :
    IsOpen {p : FairTape×FairTape | p.2∈hostTapeCylinder l (s p.1)} := by
  have eq : {p : FairTape×FairTape | p.2∈hostTapeCylinder l (s p.1)} =
    ⋂ i : Fin l,{p : FairTape×FairTape | p.2 i=(s p.1) i} := by
    ext p
    simp [hostTapeCylinder]
  rw [eq]
  apply isOpen_iInter_of_finite
  intro i
  have h₀ : Continuous (fun p : FairTape×FairTape=>p.2 i) :=
    (continuous_apply i.val).comp continuous_snd
  have h₁ : Continuous (fun p : FairTape×FairTape=>(s p.1) i) :=
    (continuous_apply i.val).comp (hs.comp continuous_fst)
  exact (isOpen_discrete ({b : Bool×Bool | b.1=b.2})).preimage (h₀.prodMk h₁)

set_option maxHeartbeats 850000 in
theorem hostTapeLift_step (U : Set (FairTape×FairTape)) (hU : IsOpen U)
    (dense : ∀ z : FairTape,Dense {x : FairTape | (z,x)∈U})
    (l : ℕ) (s : FairTape→FairTape) (hs : Continuous s) :
    ∃ (L : ℕ) (q : FairTape→FairTape),l<L ∧ Continuous q ∧
      ∀ z x,x∈hostTapeCylinder L (q z)→x∈hostTapeCylinder l (s z) ∧ (z,x)∈U := by
  let A := ({p : FairTape×FairTape | p.2∈hostTapeCylinder l (s p.1)})∩U
  have hA : IsOpen A := (hostTapePrefixPair_open l hs).inter hU
  have near (z : FairTape) : ∃ (x : FairTape) (i j : ℕ),
      hostTapeCylinder i z ×ˢ hostTapeCylinder j x ⊆ A := by
    obtain ⟨x,xu,xp⟩ := (dense z).inter_nhds_nonempty
      ((hostTapeCylinder_open l (s z)).mem_nhds (hostTapeCylinder_self _ _))
    have hzx : (z,x)∈A := ⟨xp,xu⟩
    obtain ⟨V,W,oV,oW,zV,xW,hVW⟩ := isOpen_prod_iff.mp hA z x hzx
    obtain ⟨i,hi⟩ := hostTapeCylinder_basis oV zV
    obtain ⟨j,hj⟩ := hostTapeCylinder_basis oW xW
    exact ⟨x,i,j,fun p hp=>hVW ⟨hi hp.1,hj hp.2⟩⟩
  choose x N M hx using near
  obtain ⟨F,hF⟩ := (isCompact_univ : IsCompact (univ : Set FairTape)).elim_finite_subcover
    (fun z=>hostTapeCylinder (N z) z) (fun z=>hostTapeCylinder_open _ _) (by
      intro z _
      exact mem_iUnion.2 ⟨z,hostTapeCylinder_self _ _⟩)
  let H := F.sup N
  let L := max (l+1) (F.sup M)
  have match₀ (p : Fin H→Bool) : ∃ z∈F,hostTapePad p∈hostTapeCylinder (N z) z := by
    obtain ⟨z,hz⟩ := mem_iUnion.1 (hF (mem_univ (hostTapePad p)))
    obtain ⟨hzF,hzU⟩ := mem_iUnion.1 hz
    exact ⟨z,hzF,hzU⟩
  choose c hcF hcZ using match₀
  let tp (z : FairTape) (i : Fin H) := z i.val
  let q (z : FairTape) := x (c (tp z))
  have cq : Continuous q :=
    (continuous_of_discreteTopology : Continuous (fun p : Fin H→Bool=>x (c p))).comp
      (continuous_pi_iff.2 fun i=>continuous_apply i.val)
  refine ⟨L,q,(Nat.lt_succ_self l).trans_le (le_max_left _ _),cq,?_⟩
  intro z y hy
  let r := c (tp z)
  have hrF : r∈F := hcF _
  have zU : z∈hostTapeCylinder (N r) r := by
    intro i
    have hi : i.val<H := i.isLt.trans_le (Finset.le_sup (f:=N) hrF)
    have h := hcZ (tp z) i
    change hostTapePad (tp z) i.val=r i.val at h
    simpa only [hostTapePad,dite_eq_left hi,tp] using h
  have hL : M r≤L := (Finset.le_sup (f:=M) hrF).trans (le_max_right _ _)
  have hY : y∈hostTapeCylinder (M r) (x r) :=
    hostTapeCylinder_mono hL (show y∈hostTapeCylinder L (x r) from hy)
  exact hx r (show (z,y)∈hostTapeCylinder (N r) r ×ˢ hostTapeCylinder (M r) (x r) from ⟨zU,hY⟩)

theorem hostTape_Borel_continuous_denseGdelta (f : FairTape→FairTape) (mf : Measurable f) :
    ∃ U : Set FairTape,IsGδ U ∧ Dense U ∧ ContinuousOn f U := by
  have bit (i : ℕ) (b : Bool) := (((measurable_pi_apply i).comp mf)
    (measurableSet_singleton b)).residualEq_isOpen
  choose O ho he using bit
  have hgood : ∀ᶠ x in residual FairTape,∀ i b,f x i=b ↔ x∈O i b :=
    eventually_countable_forall.2 fun i=>eventually_countable_forall.2 fun b=>
      (he i b).mono fun x h=>Iff.of_eq h
  obtain ⟨U,hU,hd,hold⟩ := eventually_residual.1 hgood
  refine ⟨U,hU,hd,continuousOn_iff_continuous_domRestrict.2 ?_⟩
  apply continuous_pi_iff.2
  intro i
  apply continuous_def.2
  intro s _
  have eq : (fun p : U=>f p.val i) ⁻¹' s =
      ⋃ b : s,(fun p : U=>p.val) ⁻¹' O i b.val := by
    ext p
    simp only [mem_preimage,mem_iUnion]
    constructor
    · intro h
      exact ⟨⟨f p.val i,h⟩,(hold p.val p.property i _).1 rfl⟩
    · rintro ⟨b,hb⟩
      exact (hold p.val p.property i b.val).2 hb ▸ b.property
  change IsOpen ((fun p : U=>f p.val i) ⁻¹' s)
  rw [eq]
  exact isOpen_iUnion fun b=>(ho i b.val).preimage continuous_subtype_val

#print axioms hostTapeLift_step
#print axioms hostTape_Borel_continuous_denseGdelta

end
end InvariantsUniversality.MarkedTable
