import GatesChain1634
import M2Forcing1634
import ProductArithmetic1634

/-! §16.3.4. The continuum and the cardinality of the set of ω₂-valued
sequences before the Cohen forcing. Both calculations use closure of
the intermediate order and the original checked enumerations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order EastonGround EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {P : Type u} [Preorder P]

/-- The extension may locally type an arbitrary array name. Simultaneous
decision of the countably many checked values suffices on each such piece. -/
theorem intermediateShort (hP : SparseSpectrum.ClosedBelow K1 P)
    {I : Type u} (hI : #I ≤ ℵ₀) (κ : Cardinal.{u}) (A : Name (PosetRO P)) :
    typed I κ A ≤ ⨆ a : I → Color κ, region (fun i : I => Raw.read A i) a := by
  refine le_of_positive_dense fun p hp => ?_
  have h := (condition_le_iff _ _).mpr hp
  let F (i : I) (x : Color κ) := beq (Raw.read A i) (checked (PosetRO P) x)
  have ht (i : I) : condition p ≤ ⨆ x, F i x := by
    have hmem := (h.trans inf_le_right).trans (iInf_le _ i)
    rw [checkedRoster_mem] at hmem
    exact hmem
  obtain ⟨q,hq,a,ha⟩ := ro_decide_short K1 hP (hI.trans_lt (lt_succ _)) F p ht
  exact ⟨q,hq,(condition_le_iff _ _).mp (le_iSup_of_le a (le_iInf ha))⟩

/-- The checked bijection remains onto every named sequence. -/
theorem intermediateCountablePower (hP : SparseSpectrum.ClosedBelow K1 P)
    {κ μ : Cardinal.{u}} (h : κ ^ ℵ₀ = μ) :
    countablePowerTruth (PosetRO P) κ μ = ⊤ := by
  have hcard : #(Color μ) = #(Color ℵ₀ → Color κ) := by
    rw [mk_arrow, lift_id, lift_id, mk_ord_toType, mk_ord_toType, mk_ord_toType, h]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let F (i : Color μ) := groundArray (PosetRO P) (e i)
  have hg : (⊤ : PosetRO P) ≤ Raw.reads (Color μ) (graph F) := (Raw.family_graph F).1.ge
  refine top_unique (le_iSup_of_le (graph F) (le_iSup_of_le F
    (le_inf (le_inf (le_inf hg ?_) ?_) ?_)))
  · refine le_iInf fun i => le_inf (le_inf ?_ (groundArray_typed _ _).ge) ?_
    · exact (le_inf (graph_read F i).ge (Raw.read_at hg i)).trans
        (Raw.atKey_congr (graph F) i _ _)
    · unfold F groundArray
      rw [graph_eq]
      exact le_iInf fun n => (graph_read _ n).ge
  · refine le_iInf fun i => le_iInf fun j => le_iInf fun hij => ?_
    obtain ⟨n,hn⟩ := Function.ne_iff.mp (e.injective.ne hij)
    have hb : beq (F i) (F j) = ⊥ := by
      unfold F groundArray
      rw [graph_eq]
      exact bot_unique ((iInf_le _ n).trans_eq (distinct hn))
    rw [hb, compl_bot]
  · refine le_iInf fun A => le_himp_iff.mpr ?_
    rw [top_inf_eq]
    refine (intermediateShort hP (I := Color ℵ₀) (mk_ord_toType _).le κ A).trans
      (iSup_le fun a => ?_)
    obtain ⟨i,rfl⟩ := e.surjective a
    refine le_iSup_of_le i ?_
    unfold F groundArray
    rw [graph_eq]
    exact le_rfl

/-- Each Boolean subset of ω agrees locally with a ground subset. The
noncollapse assumption gives the lower bound against all shorter names. -/
theorem intermediateContinuum (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1)
    (hP : SparseSpectrum.ClosedBelow K1 P)
    (hh : (cardinalCollapseTruth K1 : PosetRO P) = ⊥) :
    Power (PosetRO P) ℵ₀ K1 := by
  classical
  let N := Color (ℵ₀ : Cardinal.{u})
  have hs : #(Color K1.{u}) = #(Set N) := by
    unfold N
    rw [mk_set,mk_ord_toType,mk_ord_toType,hCH]
  obtain ⟨e⟩ := Cardinal.eq.mp hs
  let f (i : Color K1.{u}) (n : N) : PosetRO P := if n ∈ e i then ⊤ else ⊥
  refine powerFromList inf1 hh f ?_ f ?_
  · intro i j hij
    obtain ⟨k,hk⟩ := not_forall.mp (Set.ext_iff.not.mp (e.injective.ne hij))
    rw [bitsName_eq]
    refine bot_unique ((iInf_le _ k).trans ?_)
    by_cases hi : k ∈ e i
    · have hj : k ∉ e j := fun t => hk (iff_of_true hi t)
      simp [f,hi,hj]
    · have hj : k ∈ e j := Classical.byContradiction fun t => hk (iff_of_false hi t)
      simp [f,hi,hj]
  · intro v
    refine top_unique (le_of_positive_dense fun p _ => ?_)
    let T (n : N) (b : ULift.{u} Bool) := if b.down then v n else (v n)ᶜ
    have ht (n : N) : condition p ≤ ⨆ b, T n b := by
      refine le_top.trans ((show ⊤ ≤ v n ⊔ (v n)ᶜ from sup_compl_eq_top.ge).trans (sup_le ?_ ?_))
      · exact le_iSup_of_le ⟨true⟩ le_rfl
      · exact le_iSup_of_le ⟨false⟩ le_rfl
    obtain ⟨q,hq,g,hg⟩ := ro_decide_short K1 hP ((mk_ord_toType _).trans_lt (lt_succ _)) T p ht
    obtain ⟨i,hi⟩ := e.surjective {n : N | (g n).down = true}
    refine ⟨q,hq,(condition_le_iff _ _).mp (le_iSup_of_le i ?_)⟩
    rw [bitsName_eq]
    refine le_iInf fun n => ?_
    cases hb : (g n).down <;> simpa [f,hi,T,hb] using hg n

theorem intermediatePower (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1)
    (hP : SparseSpectrum.ClosedBelow K1 P)
    (hh : (cardinalCollapseTruth K1 : PosetRO P) = ⊥) :
    Power (PosetRO P) ℵ₀ K1 ∧ countablePowerTruth (PosetRO P) K2 K2 = ⊤ :=
  ⟨intermediateContinuum hCH hP hh,intermediateCountablePower hP (lowPowers hCH).2.1⟩

theorem preparationIntermediatePower (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1)
    (prep : IU1635.Preparation K2.{u} K3 K1) :
    Power (PosetRO (IU1635.Q K2.{u} K3 K1)) ℵ₀ K1 ∧
    countablePowerTruth (PosetRO (IU1635.Q K2.{u} K3 K1)) K2 K2 = ⊤ :=
  intermediatePower hCH prep.2.1 (prep.2.2.2.1.1 K1 inf1)

theorem gatesIntermediatePower {g : IU1635.Gates K3.{u} K1}
    (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1)
    (prep : IU1635.Preparation K2.{u} K3 K1) (hc : g.Closed) (hcc : g.CC) :
    Power (PosetRO g.Full) ℵ₀ K1 ∧ countablePowerTruth (PosetRO g.Full) K2 K2 = ⊤ :=
  intermediatePower hCH (gatesClosed prep hc) (gatesPreserved prep hc hcc K1 inf1)

end IU1634
end

#print axioms IU1634.intermediateShort
#print axioms IU1634.intermediateCountablePower
#print axioms IU1634.intermediateContinuum
#print axioms IU1634.intermediatePower
#print axioms IU1634.preparationIntermediatePower
#print axioms IU1634.gatesIntermediatePower
