import B2StrengthTable
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

/-- The ground alphabet contains the width, predecessor/bit tag and
    clipped type. Neither the ordinal witness nor the branch is coded
    into that tag. -/
def offerRow (V : ZFCModel.{0}) (o e δ Z W K B T X ρ p i : V.obj) :=
  ∃ κ N x y A, lawfulWidth V o δ Z κ ∧ V.atPair W κ A ∧
    x = V.ordered p N ∧ y = V.ordered κ x ∧ V.atPair ρ i y ∧
    (∀ u, V.mem u N → ∃ c z, u = V.ordered c z) ∧
    ∀ c z, V.atPair N c z ↔ V.mem c K ∧ V.Map z o A ∧ typeTrial V o e B T δ X κ c z

theorem offerRow.roster (V : ZFCModel.{0}) (δ Z W K B T X ρ p : V.obj) :
    ∃ F, ∀ i, V.mem i F ↔ V.mem i δ ∧ offerRow V V.omega V.empty δ Z W K B T X ρ p i := by
  exact V.cut δ (push V.omega (push V.empty (push δ (push Z (push W (push K (push B
    (push T (push X (push ρ (V.env p)))))))))))
    (fun s => offerRow V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10)
      (s 11) (s 0)) (by
        unfold offerRow
        iterate 5 apply D.some
        apply D.both (lawfulWidth.code V 6 8 9 4)
        unfold typeTrial
        sets16410)

theorem cleanType (v : levels V δ W)
    (n : V.mem N (V.app W δ)) :
    ∃ A, V.mem A (V.app W δ) ∧ (∀ u, V.mem u A → ∃ c z, u = V.ordered c z) ∧
      ∀ c z, V.atPair A c z ↔ V.atPair N c z := by
  obtain ⟨A,s⟩ := V.cut N (V.env N) (fun s => ∃ c z, s 0 = V.ordered c z) (by sets16410)
  exact ⟨A,rank_subset_mem v n (fun _ a => ((s _).mp a).1),fun _ a => ((s _).mp a).2,
    fun _ _ => ⟨fun a => ((s _).mp a).1,fun h => (s _).mpr ⟨h,_,_,rfl⟩⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
