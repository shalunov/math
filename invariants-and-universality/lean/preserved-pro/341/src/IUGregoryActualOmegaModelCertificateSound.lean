import IUGregoryActualNativeEnvironmentFromOmegaModel
import IUGregoryExistingRawTarskiToWFSuite
import IUGregoryActualNormalizedGammaMarkedChartReceipts
import IUGregoryActualGammaUncountableFromMarkedPair

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

/-- The actual printed reverse verification half: an ambient coded
omega-model may be ill founded. The literal chosen chart forces
both roots into its true part; the accepted original Borel truth
tables give every needed original marked formula on fixed tuples.
Native typing, Legal, scheduling, two exact decoders and Zorn then
give an uncountable model on the unchanged original signature. -/
theorem uncountable_actual_sigma_from_omega_model_tables
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ} {Rank : Type} [LinearOrder Rank]
    (H : OmegaStandard E nums omega)
    (rk : ℕ→Rank) (up : ∀ x y,rawMem E x y → rk x<rk y)
    (cofinal : ∀ y a,a<rk y→∃ x,rawMem E x y ∧ a≤rk x)
    (coll : RawCollectsBoundedRankMin rk (rawMem E))
    (ext : ∀ a b,(∀ i,rawMem E i a ↔ rawMem E i b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (sigma : Formula 0) (infPath : List ℕ)
    (hInf : literalGammaAt ⟨0,sigma⟩ infPath=some ⟨0,infiniteDomainSentence⟩)
    (chart : List ℕ→ℕ) (hChart : ExactLiteralGammaRawAddressChart (E:=E) nums ⟨0,sigma⟩ chart)
    (B : RawBank) (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (R S : RelationTape ℕ) (T U : RawTruth) (f : ℕ→ℕ) (hi : Injective f) (hp : ¬Surjective f)
    (readL : B.validTruth (addressEqualityTape nums R) T)
    (readU : B.validTruth (addressEqualityTape nums S) U)
    (same : T.agrees U f) (top : T 0 (chart []+4) Fin.elim0=true) :
    ∃ (Z : Type) (V : RelationTape Z),¬Countable Z ∧ sigma.realize V Fin.elim0 := by
  obtain ⟨M⟩ := NormalizedActualWFPart.exists_of_standard H
  obtain ⟨A⟩ := M.actual_native_environment_exists rk up cofinal coll ext pair sep union
  let j := M.initial_embedding
  have numsRead (i : ℕ) : j.put (M.nfNums i)=nums i := M.numeral_address i
  obtain ⟨sigmaRead,infRead,rootEq,_⟩ := normalizedGamma_actual_marked_receipts_from_initial_chart.{0}
    j numsRead M.literalGamma_covers_accessible H M.standard_normalized A.parser A.tags A.negTag A.binderTag
    sigma infPath hInf chart hChart
  have elem := RawBank.original_fragment_elementary_from_existing_tables j numsRead A parser R S T U f
    readL readU same
  let L := B.as_countable_tarski_read parser R T readL
  have correctness := L.well_founded_typed_correct j numsRead A R sigmaRead.typed
  have rootTrue : L.value 0 (j.put sigmaRead.root) Fin.elim0 := by
    change T 0 (j.put sigmaRead.root+4) Fin.elim0=true
    simpa only [rootEq] using top
  let I := addressEqualityTape M.nfNums R
  have id : ∀ v : Fin 2→ℕ,I 2 (M.nfNums 0) v ↔ v 0=v 1 :=
    fun v=>addressEqualityTape_at M.nfNums M.standard_normalized.nat_injective R 0 v
  have e : originalAddressTape M.nfNums I=R := by
    funext k l t
    exact propext (addressEqualityTape_at M.nfNums M.standard_normalized.nat_injective R (l+1) t)
  have sig : sigma.realize R Fin.elim0 := by
    have raw := (correctness.2 Fin.elim0).mp rootTrue
    have h := (sigmaRead.truth ℕ I id Fin.elim0).mp raw
    change sigma.realize (originalAddressTape M.nfNums I) Fin.elim0 at h
    rwa [e] at h
  exact A.uncountable_original_model_from_actual_marked_pair R S f hi hp elem sigma sigmaRead infRead sig

end InvariantsUniversality.GregoryFragment
