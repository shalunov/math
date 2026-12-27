import IU11122CheckedPair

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

variable {O Λ Δ Γ Ξ Φ Ψ Θ : V.obj}

variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem checked_zero_cut (hz : ZeroCut V x) : ZeroCut 𝓔 (ι x) := by
  have eq : ι (plusQ (0 : N V) 1) = plusQ (0 : N 𝓔) 1 := by
    have one : carry P gen 1 = 1 := N.ext (check_tag_one P gen)
    rw [check_plus P gen,one]; rfl
  have compare (s) (hs : SignedQ V s) :
      SignedLT 𝓔 (ι s) (plusQ 0 1) ↔ SignedLT V s (plusQ 0 1) := by
    rw [← eq]
    exact signedLT_check P gen hs (sign_plus 0 N.one_pos)
  intro t
  constructor
  · intro m
    obtain ⟨s,ms,rfl⟩ := (old_members P gen x _).mp m
    obtain ⟨hs,lt⟩ := (hz _).mp ms
    exact ⟨signedQ_check P gen hs,(compare _ hs).mpr lt⟩
  rintro ⟨ht,lt⟩
  obtain ⟨s,hs,rfl⟩ := signed_old P gen ht
  exact (old_iff P gen _ _).mpr ((hz _).mpr ⟨hs,(compare _ hs).mp lt⟩)

theorem checked_symbols {S' : (𝓔).obj} (sz : Symbols V k S z)
    (ht : ∀ x, (𝓔).mem x S' ↔ SignedCut 𝓔 x) : Symbols 𝓔 (ι k) S' (ι z) :=
  ⟨ht,signed_map_check P gen sz.1 ht sz.2.1,checked_inj P gen sz.2.1 sz.2.2⟩

theorem checked_rows {S' : (𝓔).obj} (sz : Symbols V k S z)
    (ht : ∀ x, (𝓔).mem x S' ↔ SignedCut 𝓔 x) (rows : RowsAt V k S z l h) :
    RowsAt 𝓔 (ι k) S' (ι z) (ι l) (ι h) := by
  refine ⟨signed_map_check P gen sz.1 ht rows.1,?_⟩
  rcases rows.2 with ⟨rfl,rfl,zh⟩|⟨ml,act⟩
  · refine .inl ⟨rfl,rfl,?_⟩
    intro u mu
    obtain ⟨n,mn,rfl⟩ := (old_members P gen V.omega _).mp mu
    rw [check_app P gen rows.1 mn]
    exact checked_zero_cut P gen (zh _ mn)
  refine .inr ⟨check_map P gen ml,?_⟩
  intro u mu
  obtain ⟨n,mn,rfl⟩ := (old_members P gen V.omega _).mp mu
  rw [check_app P gen rows.1 mn,act _ mn,check_app P gen ml mn,
    check_app P gen sz.2.1 (ml.2 _ mn).1]

variable {N : V.obj}
theorem checked_readback {S' α' β' E' H' Y' F' M' : (𝓔).obj}
    (sc : SymbolChart V k S z X J W C π Q K ρ N O Z d α β E H)
    (ht : ∀ x, (𝓔).mem x S' ↔ SignedCut 𝓔 x) (ch : RealChart 𝓔 (ι d) S' α' β' E' H')
    (rd : PairReader 𝓔 S' (ι π) (ι ρ) Y' F' M') (mi : V.mem i X) :
    let w := (𝓔).app H' ((𝓔).app (ι Z) (ι i))
    w = ι (V.app O i) ∧ (𝓔).mem w Y' ∧
      (𝓔).app F' w = ι (V.app C i) ∧ (𝓔).app M' w = ι (V.app N i) := by
  dsimp only
  rw [check_app P gen sc.reals mi,sc.encode i mi,
    checked_decode P gen sc.chart.1 ch.1 ch.2.1 ((V.laws.power_spec _ _).mp (sc.words.2 _ mi).1)]
  exact ⟨rfl,pair_recover (checked_slots P gen sc.slots) ht rd
    (checked_input P gen sc.sym.1 ht (sc.data _ mi))⟩

end
end IU11122
