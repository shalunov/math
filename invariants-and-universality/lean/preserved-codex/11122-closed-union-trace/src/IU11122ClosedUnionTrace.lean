import IU11122RationalLayerTrace

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S c K H R Q p L U M W A B F J t n m x : V.obj}

variable {ord : Forcing.Order V.toSets} (P : Presentation ord) {G : Set V.obj}
    (gen : Generic ord G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem repeated_layer_trace {S' c' K' H' R' t' A' B' F' J' : (𝓔).obj}
    (tr : RationalLayerTrace P gen S c K H R Q t A B F J S' c' K' H' R' t' A' B' F' J')
    (mn : V.mem n V.omega) (mm : V.mem m V.omega) (eq : V.app Q n = V.app Q m) :
    (V.app A n = V.app A m ∧ V.app B n = V.app B m) ∧
    (𝓔).app A' (ι n) = (𝓔).app A' (ι m) ∧ (𝓔).app B' (ι n) = (𝓔).app B' (ι m) := by
  have same : (𝓔).app (ι Q) (ι n) = (𝓔).app (ι Q) (ι m) :=
    (tr.codes.row n mn).trans ((congrArg ι eq).trans (tr.codes.row m mm).symm)
  have mn' : (𝓔).mem (ι n) (𝓔).omega := (old_iff P gen n V.omega).mpr mn
  have mm' : (𝓔).mem (ι m) (𝓔).omega := (old_iff P gen m V.omega).mpr mm
  exact ⟨layers_repeat tr.ground mn mm eq,
    layers_repeat (n := ι n) (m := ι m) tr.fresh mn' mm' same⟩

/-- In the extension, an all-padding row closes to the whole of S',
including every new point. -/
theorem padded_layer_trace {S' c' K' H' R' t' A' B' F' J' : (𝓔).obj}
    (tr : RationalLayerTrace P gen S c K H R Q t A B F J S' c' K' H' R' t' A' B' F' J')
    (mn : V.mem n V.omega) (pad : ∀ i, V.mem i V.omega → V.app (V.app Q n) i = openPad V) :
    (V.app A n = V.empty ∧ V.app B n = S ∧ F = S ∧ J = V.empty) ∧
    (𝓔).app A' (ι n) = (𝓔).empty ∧ (𝓔).app B' (ι n) = S' ∧ F' = S' ∧ J' = (𝓔).empty := by
  obtain ⟨_,_,row⟩ := tr.aligned n mn
  have mn' : (𝓔).mem (ι n) (𝓔).omega := (old_iff P gen n V.omega).mpr mn
  refine ⟨layers_pad tr.ground mn pad,layers_pad (n := ι n) tr.fresh mn' ?_⟩
  intro i mi
  rw [tr.codes.row n mn]
  exact ((row.padding pad).2.2 i mi).1

/-- An internal graph Q may come typed into a smaller range Y. Build
the whole ground recipe space and keep exactly that same graph. -/
theorem closed_union_trace {S' c' : (𝓔).obj} {Y : V.obj}
    (hs : ∀ x, V.mem x S ↔ SignedCut V x) (rc : Rays V S c)
    (hs' : ∀ y, (𝓔).mem y S' ↔ SignedCut 𝓔 y) (rc' : Rays 𝓔 S' c')
    (book : OpenBook V S c K H) (mq : V.Map Q V.omega Y)
    (typed : ∀ p, V.mem p Y → V.Map p V.omega K) :
    ∃ R K' H' R' t A B F J t' A' B' F' J',
      RecipeSpace V K R ∧ V.Map Q V.omega R ∧
      RationalLayerTrace P gen S c K H R Q t A B F J S' c' K' H' R' t' A' B' F' J' := by
  obtain ⟨R,sp⟩ := recipe_space V K
  have map : V.Map Q V.omega R :=
    ⟨mq.1,fun n mn => ⟨(sp _).mpr (typed _ (mq.2 n mn).1),(mq.2 n mn).2⟩⟩
  obtain ⟨K',H',R',t,A,B,F,J,t',A',B',F',J',tr⟩ :=
    rational_layer_trace P gen hs rc hs' rc' book sp map
  exact ⟨R,K',H',R',t,A,B,F,J,t',A',B',F',J',sp,map,tr⟩

end
end IU11122
