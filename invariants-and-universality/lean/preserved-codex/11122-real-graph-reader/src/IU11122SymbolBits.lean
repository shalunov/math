import IU11122CheckedRoster

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

variable {N O Λ Δ Γ Ξ Φ Ψ Θ : V.obj}

/-- A lookup description in terms of the *decoded symbols alone*.
It does not take the old index roster l as a parameter. -/
def SymbolBits (V : ZFCModel.{0}) (k z J h bits D : V.obj) :=
  V.Map D J V.two ∧ (k = V.empty → ∀ a, V.mem a J → V.app D a = V.empty) ∧
    ∀ n m u, V.mem n V.omega → V.mem m V.omega → V.mem u k →
      V.app h n = V.app z u →
      V.app D (V.ordered n m) = V.app bits (V.ordered u m)

theorem row_recovers (sz : Symbols V k S z) (rows : RowsAt V k S z l h)
    (mn : V.mem n V.omega) (mu : V.mem u k) :
    V.app h n = V.app z u ↔ V.atPair l n u := by
  rcases rows.2 with ⟨rfl,_,_⟩|⟨ml,act⟩
  · exact (V.laws.empty_spec _ mu).elim
  rw [act _ mn]
  constructor
  · intro eq
    have e := sz.2.2 _ _ (ml.2 _ mn).1 mu eq
    exact e ▸ (ml.2 _ mn).2
  exact fun h => congrArg (V.app z) (map_at ml h)

theorem routed_bits {bits : V.obj} (sz : Symbols V k S z) (rows : RowsAt V k S z l h) :
    SymbolBits V k z J h bits D ↔ BitStream V k J l bits D := by
  constructor
  · rintro ⟨md,zero,lookup⟩
    refine ⟨md,zero,fun n m u mn mm nu => ?_⟩
    have mu : V.mem u k := by
      rcases rows.2 with ⟨_,rfl,_⟩|⟨ml,_⟩
      · exact (V.laws.empty_spec _ nu).elim
      exact (pair_domain ml nu).2
    exact lookup _ _ _ mn mm mu ((row_recovers sz rows mn mu).mpr nu)
  rintro ⟨md,zero,lookup⟩
  exact ⟨md,zero,fun n m u mn mm mu eq =>
    lookup _ _ _ mn mm ((row_recovers sz rows mn mu).mp eq)⟩

theorem symbol_bits_unique {bits : V.obj} (jp : V.Product V.omega V.omega J)
    (rows : RowsAt V k S z l h)
    (left : SymbolBits V k z J h bits D) (right : SymbolBits V k z J h bits F) : D = F := by
  apply maps_same left.1 right.1
  intro t mt
  rcases rows.2 with ⟨ek,_,_⟩|⟨ml,act⟩
  · exact (left.2.1 ek _ mt).trans (right.2.1 ek _ mt).symm
  obtain ⟨n,m,mn,mm,rfl⟩ := (jp _).mp mt
  have mu := (ml.2 _ mn).1
  exact (left.2.2 _ _ _ mn mm mu (act _ mn)).trans
    (right.2.2 _ _ _ mn mm mu (act _ mn)).symm

end
end IU11122
