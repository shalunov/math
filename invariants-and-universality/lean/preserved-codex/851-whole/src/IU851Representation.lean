import IU851FairIdentity
import IU845ZeroOne

/-! InvariantChoice.tex, inv:t:rep (§8.5.1). All quantifiers over events,
graphs, representatives, relations and codes are in the same model. -/
open IU823FO
namespace IU851
open Join
universe u
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem internal_zero_one_clause (M : Model.{u}) : ZeroOneClause M := by
  intro ad Y q κ s c k
  let W := fullSets M Y κ
  obtain ⟨Z,_,_,_,_,_,hu,_,_,uniq,sc,_,_,ct,rt,pt⟩ := join851 M ad Y q κ s c k
  have bridge (coin : M.obj) (f : ProviderCoin M coin) :
      IU845.Commutes M.omega (C M) coin M.empty Y W ↔
      IU845.Represented M.omega (C M) (full M) Y q (recode M κ) := by
    obtain ⟨_,τ,i,_,r,_⟩ := IU845.printed_internal_zero_one_8_4_5 M.obj Z
      M.omega (C M) coin M.empty (full M) Y q W (sc coin f).1 hu
    rw [uniq τ i] at r
    exact r.symm
  refine ct.trans ((tests_transport _ _).trans
    (Iff.trans ?_ (pt.trans ((covers_transport _ _ _).symm.trans rt.symm))))
  constructor
  · rintro ⟨coin,f,h⟩
    exact (bridge coin f).mp h
  intro h
  obtain ⟨coin,t,_⟩ := fair_existsUnique ad
  have f := coin_encode t
  exact ⟨_,f,(bridge _ f).mpr h⟩

/-- Representation, for arbitrary internal surjections with countable fibres. -/
theorem printed_representation_8_5_1 (M : Model.{u}) : Representation851 M :=
  (representation_851_exact_reduction M).mpr (internal_zero_one_clause M)

end IU851
