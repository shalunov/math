import CosetsExhaustion1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Cosets
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic

def Prepared (s : Layer G) (D : GroupCode V) :=
  (∃ f : Character s.K D, Faithful f) ∧ ∃ A B, Exhaustion s.K A B

theorem Layer.prepare (s : Layer G) (u : Receives H) (b : V.AtMost G.carrier V.omegaTwo) :
    Prepared s H := ⟨s.central.embed b u,s.central.stages⟩

variable {H : V.obj}

theorem common_target (t : ScaleAt V T) :
    ∃ D : GroupCode V, Abelian D ∧ Divisible D ∧ V.AtMost D.carrier V.omegaTwo ∧ Receives D ∧
    (∀ X M o I E, ∀ h : Conjugation.Book V.toSets X M o I E,
      ∀ a : ¬Alternation.GroupCase.Failure V.toSets E, V.AtMost X V.omegaTwo →
      Prepared (ofBook h a) D) ∧
    (∀ A B e L E X o H M, Expansion.Alphabet V.toSets V.empty L →
      Expansion.Fits V.toSets V.empty A B e L E X o H M →
      ¬ Expansion.FailsTriple V.toSets V.empty A B e L E → V.AtMost X V.omegaTwo →
      ∃ d : Integral V X o (Expansion.act V H), Prepared d.prod.layer D) := by
  obtain ⟨D,a,g,c,u⟩ := universal_at_lambda t
  refine ⟨D,a,g,c,u,fun _ _ _ _ _ h p b => (ofBook h p).prepare u b,?_⟩
  intro A B e L E X o H M l h p b
  obtain ⟨d⟩ := ofFits l h p
  exact ⟨d,d.prod.layer.prepare u (by rw [d.carrier];exact b)⟩
end Cosets
end Interval
end IU1636.Relative
