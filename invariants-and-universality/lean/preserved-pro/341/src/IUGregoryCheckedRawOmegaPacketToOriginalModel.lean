import IUGregoryActualOmegaModelCertificateSound
import IUGregoryBorelExistingProperTarskiPacket

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

/-- Closed join from the same checked Borel raw packet. The actual
rank order is decoded on a private rank carrier and is never
identified with ordinary Nat ordering. The top read is at the
literal chart root, on the same lower model and empty assignment. -/
theorem uncountable_actual_sigma_from_checked_raw_packet
    (C : RawOmegaRankCode) (hC : C.ExactNativeAxioms)
    (sigma : Formula 0) (infPath : List ℕ)
    (hInf : literalGammaAt ⟨0,sigma⟩ infPath=some ⟨0,infiniteDomainSentence⟩)
    (chart : List ℕ→ℕ)
    (hChart : ExactLiteralGammaRawAddressChart (E:=C.mem) C.nums ⟨0,sigma⟩ chart)
    (B : RawBank) (R S : RelationTape ℕ) (T U : RawTruth) (f : ℕ→ℕ)
    (checks : RawOmegaTableChecks C (chart []) B R S T U f) :
    ∃ (Z : Type) (V : RelationTape Z),¬Countable Z ∧ sigma.realize V Fin.elim0 := by
  obtain ⟨H,ext,pair,sep,union,ord,hUp,hCof,hColl⟩ := hC
  obtain ⟨parser,hi,hp,readL,readU,same,top⟩ := checks
  let rankOrder : LinearOrder (ULift.{0} ℕ) := C.decodedRankOrder ord
  let : LE (ULift.{0} ℕ) := rankOrder.toPartialOrder.toPreorder.toLE
  let : LT (ULift.{0} ℕ) := rankOrder.toPartialOrder.toPreorder.toLT
  let rk (a : ℕ) : ULift.{0} ℕ := ULift.up (C.rank a)
  have up (a b : ℕ) (hab : C.R a b) : rk a<rk b := by
    change C.LTread (C.rank a) (C.rank b)
    exact hUp a b hab
  have cofinal (b : ℕ) (a : ULift.{0} ℕ) (ha : a<rk b) : ∃ x,C.R x b ∧ a≤rk x := by
    change C.LTread a.down (C.rank b) at ha
    change ∃ x,C.R x b ∧ C.LEread a.down (C.rank x)
    exact hCof b a.down ha
  have coll : RawCollectsBoundedRankMin rk C.R := fun n q s=>hColl n q s
  exact uncountable_actual_sigma_from_omega_model_tables H rk up cofinal coll ext pair sep union
    sigma infPath hInf chart hChart B parser R S T U f hi hp readL readU same top

end InvariantsUniversality.GregoryFragment
