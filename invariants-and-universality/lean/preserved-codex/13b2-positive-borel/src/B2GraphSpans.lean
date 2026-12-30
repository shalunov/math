import B2RankProjection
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
variable {δ i j m n d e χ κ z r w t₀ I J E C : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}

open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
structure graphSpan (V : ZFCModel.{0}) (B i κ χ d : V.obj) : Prop where
  anchor : V.Ordinal i
  above : V.mem V.omega i
  cap : V.Ordinal κ
  next : V.mem i κ
  strip : V.sub χ κ
  length : ∃ p, risingTuple V d χ p
  agree : ∀ m, V.mem m V.omega → ∀ z t, risingTuple V m χ z → risingTuple V m χ t →
    MarkAgreement V B (graphSeed V B i κ z t)

def graphSpans (V : ZFCModel.{0}) :=
  ∀ B γ, V.Ordinal γ → V.sub B γ → ∀ d k, V.Ordinal d → V.Ordinal k →
    ∃ i κ χ, V.mem k i ∧ graphSpan V B i κ χ d

theorem risingTuple.restrict_length (r : risingTuple V n X f) (p : V.sub m n) :
    ∃ F, risingTuple V m X F := by
  obtain ⟨g,a,b⟩ := restrict_map r.1 p
  have t i (h : V.mem i m) : V.app g i = V.app f i := (map_at r.1 (b _ (a.2 _ h).2)).symm
  refine ⟨g,a,?_⟩
  intro i j x y q
  rw [t _ x,t _ y]
  exact r.2 _ _ (p _ x) (p _ y) q

theorem graphSpan.joint_length (o : V.Ordinal d) :
    ∃ n, V.Ordinal n ∧ V.sub d n ∧ V.sub V.omegaOne n := by
  have w := V.laws.omegaOne_spec.1.1
  rcases ord_compare o w with h|h
  · exact ⟨d,o,fun _ b => b,h⟩
  exact ⟨V.omegaOne,w,w.1 _ h,fun _ b => b⟩

end IU13B2.Dyadic.InternalTree.Loom
