import IU13BMountLosProjection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Los
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}

theorem relation (M : ZFCModel.{0}) (Q κ Λ E P G n U V K : M.obj) :
    ∃ L, ∀ D B, M.atPair L D B ↔ M.sub D U ∧ M.sub B V ∧
      M.atPair K D D ∧ TruthLift M Q κ Λ E P G n D B := by
  obtain ⟨L,l⟩ := M.relate (M.power U) (M.power V)
    (push K (push Q (push κ (push Λ (push E (push P (push G (M.env n))))))))
    (fun v => M.atPair (v 2) (v 0) (v 0) ∧
      TruthLift M (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 0) (v 1))
    (by unfold TruthLift TruthSlice Array RowAt SeedAt; sets16410)
  change M.Rel (M.power U) (M.power V) L (fun D B =>
    M.atPair K D D ∧ TruthLift M Q κ Λ E P G n D B) at l
  refine ⟨L,?_⟩
  intro D B
  constructor
  · intro h
    obtain ⟨_,_,d,b,e⟩ := l.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨(M.laws.power_spec _ _).mp d,(M.laws.power_spec _ _).mp b,(l.2 _ _ d b).mp h⟩
  rintro ⟨s,t,e⟩
  exact (l.2 _ _ ((M.laws.power_spec _ _).mpr s) ((M.laws.power_spec _ _).mpr t)).mpr e

def Selects (M : ZFCModel.{0}) (Q κ : M.obj) :=
  ∀ n, M.mem n M.omega → ∀ U, codes M n Q U → ∀ D,
    (∀ K, Closed M n Q Q U U K → M.atPair K D D) →
    ∀ i, M.mem i n → Resolves M Q κ n D i

end Los
end IU13B1.Neeman
