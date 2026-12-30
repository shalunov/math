import B2SpanLift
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

theorem captures.span_agree {A D : (extension M g).obj}
    (c : captures M g A D B α β T) (h : graphSpan V B i κ χ d)
    (a : V.mem α i) (b : V.mem β i)
    (mw : V.mem m V.omega) (l : risingTuple V m χ z) (q : risingTuple V m χ r)
    (ψ : Formula) (read : ∀ x, insidePredicate (extension M g).mem
      (sharpMarkedGenericImage M g B) D ψ x ↔ sharpLiteralConstructible (extension M g) A x) :
    MarkAgreement (extension M g) A (graphSeed (extension M g) A (check M g i)
      (check M g κ) (check M g z) (check M g r)) := by
  let E := extension M g
  let I := sharpMarkedGenericImage M g B
  obtain ⟨X,Y,f,u,τ,ρ,ξ,p⟩ := c.data
  intro s t v φ
  have move (n) : spanEntry M g T B i κ z r (push D s n) (push D t n) := by
    cases n with
    | zero => exact .inl (c.right.move _)
    | succ j =>
      change spanEntry M g T B i κ z r (s j) (t j)
      rcases v j with ⟨eq,mk|lo|cap⟩|pair
      · rw [←eq,mk]
        exact .inl (c.left.move _)
      · obtain ⟨x,lx,e⟩ := ((checkInclusion M g).members i _).mp lo
        have ox := ord_mem h.anchor lx
        exact .inl (.inl ⟨x,x,ox,ox,.inl ⟨rfl,.inr (.inl lx)⟩,e,e.trans eq⟩)
      · exact .inl (.inl ⟨κ,κ,h.cap,h.cap,.inl ⟨rfl,.inr (.inr rfl)⟩,
          cap.symm,cap.symm.trans eq⟩)
      exact .inr pair
  have same := p.lift_span g (h.packet_move mw l q a b)
    (h.graph_data mw l) (h.graph_data mw q) _ _ move
    (sharpRelativize ψ 0 (sharpRename Nat.succ φ))
  rw [restrictInside,restrictInside] at same
  have eq : insidePredicate E.mem I D ψ = sharpLiteralConstructible E A :=
    funext fun x => propext (read x)
  change sharpClassSat E.mem (insidePredicate E.mem I D ψ) (push D s) (sharpRename Nat.succ φ) ↔
    sharpClassSat E.mem (insidePredicate E.mem I D ψ) (push D t) (sharpRename Nat.succ φ) at same
  rw [eq,sharp_class_rename,sharp_class_rename] at same
  exact same

end IU13B2.Dyadic.InternalTree.Loom
