import CompositeCount1634

/-! Exact conditional join for §16.3.4. The successive forcing
producer supplies a complete embedding, the low preservation and
size facts, and a single named binary realization on its final algebra.
No evaluation from the intermediate algebra to Prop occurs here. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.FaceRead
open Cardinal Order EastonGround EastonBV EastonBV.Name IU1631 IU1632 IU1634.Borel
open IU.Model1636 IU.Root.Ch17.JointGroups
variable {B : Type} [CompleteBooleanAlgebra B]

theorem preserve_omega (B : Type) [CompleteBooleanAlgebra B] :
    (cardinalCollapseTruth ℵ₀ : B) = ⊥ := by
  refine preserved_of_noShortPartition fun I hI x => bot_unique ?_
  obtain ⟨inst⟩ := lt_aleph0_iff_fintype.mp hI
  let e := (Fintype.equivFin I).symm
  refine finitePieces (fun i => x (e i)) fun z b hb hz => ?_
  have small : #(Set.range z) < ℵ₀ :=
    mk_range_le.trans_lt (lt_aleph0_iff_finite.mpr (inferInstance : Finite (Fin (Fintype.card I))))
  obtain ⟨d,hd⟩ : ∃ d, d ∉ Set.range z := by
    by_contra! hn
    rw [Set.eq_univ_of_forall hn,mk_univ,mk_ord_toType] at small
    exact lt_irrefl _ small
  have cov : b ≤ ⨆ i, (x i).piece d := hb.trans (iInf_le _ d)
  refine (le_inf le_rfl cov).trans ?_
  rw [inf_iSup_eq]
  refine iSup_le fun i => ?_
  obtain ⟨k,rfl⟩ := e.surjective i
  exact (inf_le_inf_right _ (hz k)).trans
    ((x (e k)).apart (fun h => hd ⟨k,h⟩)).le_bot

theorem preserve_all (ht : Result B theta) (hν : (cardinalCollapseTruth nu : B) = ⊥)
    (hc : IU1633.Names.NamedContinuum B lam)
    (μ : Cardinal.{0}) (hm : ℵ₀ ≤ μ) : (cardinalCollapseTruth μ : B) = ⊥ := by
  rcases hm.eq_or_lt with rfl|h
  · exact preserve_omega B
  have h1 : nu ≤ μ := k1_eq.symm.trans_le (succ_le_of_lt h)
  rcases h1.eq_or_lt with rfl|h1
  · exact hν
  have h2 : lam ≤ μ := succ_nu.symm.trans_le (succ_le_of_lt h1)
  rcases h2.eq_or_lt with rfl|h2
  · exact hc.1
  apply ht.cardinals
  have e : succ lam = theta := (congrArg succ k2_eq.symm).trans k3_eq
  exact e.symm.trans_le (succ_le_of_lt h2)

theorem final_matrix [Nontrivial B] {κ θ : Cardinal.{0}} (hp : Power B κ θ) :
    FinalPower B κ θ := by
  refine ⟨?_,fun μ hμ f => ?_⟩
  · obtain ⟨E,hE,hs,_⟩ := hp
    obtain ⟨r,hr,hcov⟩ := Raw.enumerate bot_lt_top hs.ge
    let t (i : C θ) (k : C κ) := mem (check (ordLabel κ.ord k)) (r i)
    refine ⟨t,fun g => top_unique ?_⟩
    have bound := hcov (bitsName g)
    rw [hE,bitsName_sub,top_inf_eq] at bound
    refine bound.trans (iSup_mono fun i => ?_)
    have norm := normalize_check_subset (ordPreset κ.ord) ((hr i).trans_eq (hE _))
    rw [check_ordPreset] at norm
    have he : ⊤ ≤ beq (r i) (bitsName (t i)) := norm
    exact ((le_inf le_rfl (le_top.trans he)).trans (beq_trans _ _ _)).trans_eq
      (bitsName_eq _ _)
  · obtain ⟨v,hv⟩ := freshBits hp ((mk_ord_toType μ).trans_lt hμ) f
    exact ⟨v,fun i => (bitsName_eq _ _).symm.trans (hv i)⟩

/-- Low-level raw data consumed by the count. The finite support and
iteration arguments establishing these inputs belong to §16.3.6. -/
def CompositeInput (W : Name B) : Prop :=
  DensityLE B theta ∧ Width B ∧ (cardinalCollapseTruth nu : B) = ⊥ ∧
  IU1633.Names.NamedContinuum B lam ∧ sub W (IU1633.Names.space B (Fin 2)) = ⊤ ∧
  IU1633.Names.NamedFSigma (Fin 2) W ∧
  IU1633.Names.universalTruth (X := fun _ => Labels) axis W = ⊤

def FinalComparison {g : IU1635.Gates theta nu}
    (j : CompleteLatticeHom (PosetRO g.Full) B) (W : Name B) : Prop :=
  Function.Injective j ∧ Nontrivial B ∧
  (∀ μ : Cardinal.{0}, ℵ₀ ≤ μ → (cardinalCollapseTruth μ : B) = ⊥) ∧
  Power B lam theta ∧ Positive W ∧
  ∃ x : RealName B, ∀ y : RealName (PosetRO g.Full), equal x (j ∘ y) = ⊥

theorem apply_composite [Nontrivial B] (h : GCH₀)
    {g : IU1635.Gates theta nu} {L : IntervalLadderSystem lam nu}
    (hi : Intermediate (PosetRO g.Full) L)
    (j : CompleteLatticeHom (PosetRO g.Full) B) (hj : Function.Injective j)
    {W : Name B} (hw : CompositeInput W) : FinalComparison (g := g) j W := by
  obtain ⟨hd,ha,hν,hc,hsub,hfs,hu⟩ := hw
  have ht := composite_transfer h hd ha
  have hcard := preserve_all ht hν hc
  obtain ⟨hp,hq⟩ := composite_powers h hi j hd ha
  have data : BinaryData W :=
    ⟨hc,final_matrix hp,ht.cardinals _ le_rfl,hsub,hfs,hu⟩
  have pos := positive data
  exact ⟨hj,inferInstance,hcard,hq,pos,new_stream j hi.1 pos.1.1⟩

/-- Join at the producer's own witnesses. No choice of a second
intermediate graph is needed for the Cohen comparison. -/
theorem join_at [Nontrivial B] (h : GCH₀)
    {g : IU1635.Gates theta nu} {L : IntervalLadderSystem lam nu}
    (hs : g.Size) (hc : g.Closed) (hcc : g.CC)
    (hu : IU1635.Universal g.Full (succ nu) g.host)
    (hi : Intermediate (PosetRO g.Full) L)
    (j : CompleteLatticeHom (PosetRO g.Full) B) (hj : Function.Injective j)
    {W : Name B} (hw : CompositeInput W) :
    M3Result ∧ PlainResult ∧ GraphResult g L ∧ FinalComparison (g := g) j W := by
  obtain ⟨m,r,_⟩ := actual_comparisons h
  exact ⟨m,r,graph_at h hs hc hcc hu hi,apply_composite h hi j hj hw⟩

end IU1634.FaceRead
