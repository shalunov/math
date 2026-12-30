import B2SpanGraphImage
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

def spanEntry (M : Presentation O) (g : Generic O S) (T B i κ z r : V.obj)
    (x y : (extension M g).obj) :=
  movesValue M g T (graphSeed V B i κ z r) x y ∨ x = check M g z ∧ y = check M g r

theorem markedPacket.lift_span (h : markedPacket M α X Y β f B T u τ ρ ξ)
    (g : Generic O S) (o : ordMove V B α β (graphSeed V B i κ z r))
    (zc : sharpLiteralConstructible V B z) (rc : sharpLiteralConstructible V B r)
    (s t : Nat → (extension M g).obj)
    (p : ∀ n, spanEntry M g T B i κ z r (s n) (t n)) (φ : Formula) :
    sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) s φ ↔
      sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) t φ := by
  have data (n : Nat) :
      ∃ x y c, sharpLiteralConstructible V B x ∧ sharpLiteralConstructible V B y ∧
        markedStep V B (graphSeed V B i κ z r) 6 x y ∧
        evaluateSlot M g x c = s n ∧ evaluateSlot M g y c = t n := by
    rcases p n with a|⟨l,w⟩
    · exact h.entry o a
    have a : markedStep V B (graphSeed V B i κ z r) 0 z r := .inr ⟨rfl,rfl⟩
    exact ⟨z,r,true,zc,rc,markedStep.grow a zc rc (by decide),l.symm,w.symm⟩
  choose a b c q w e l y using data
  have fix := fun x (a : V.mem x T) =>
    tape_parameter_fixed h o.2.2.1 o.2.2.2.1 o.2.1 o.2.2.2.2 a
  have pc := fix _ h.fields.1
  have lc := fix _ h.fields.2.1
  have eq (x) (d : V.mem x M.carrier) :
      sharpSame V B (sharpForceFrame M x a) (sharpForceFrame M x b) := by
    apply o.1.step 6
    intro n
    rcases n with _|_|_|n
    · exact (fix _ (h.trans _ h.fields.1 _ d)).2
    · exact pc.2
    · exact lc.2
    exact e n
  have v := sharp_lift_names_and_checks M g pc.1 lc.1 q w eq c φ
  rwa [funext l,funext y] at v

end IU13B2.Dyadic.InternalTree.Loom
