import B2InsideRule
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

def rowStock (V : ZFCModel.{0}) (B a G : V.obj) :=
  ∀ i, V.mem i a → (∃ y, V.atPair G i y) ∧
    ∀ y, V.atPair G i y → relativeHistoryRule V (sharpMarkedDefBase V B) i G y

def insidePoint (V : ZFCModel.{0}) (I : V.obj → Prop) (B a x : V.obj) :=
  ∃ G, I G ∧ rowStock V B a G ∧ relativeHistoryRule V (sharpMarkedDefBase V B) a G x

theorem insideDef.stock (h : SharpActualInnerZF V I) (e : stepExpressed V I p B) (i g : Nat) :
    insideDef V I p (fun s => rowStock V B (s i) (s g)) := by
  have a : insideDef V I p (fun s => ∀ j, V.mem j (s i) →
      (∃ y, I y ∧ V.atPair (s g) j y) ∧
        ∀ y, I y → V.atPair (s g) j y → relativeHistoryRule V (sharpMarkedDefBase V B) j (s g) y) := by
    apply insideDef.allMem h
    apply insideDef.both
    · apply insideDef.exists
      apply insideDef.pair h
    apply insideDef.forall
    apply insideDef.imp
    · apply insideDef.pair h
    apply insideDef.rule h e
  refine a.congr fun s m => ?_
  constructor
  · intro d j r
    obtain ⟨⟨y,_,a⟩,f⟩ := d j r
    exact ⟨⟨_,a⟩,fun _ t => f _ (h.right (m _) t) t⟩
  intro d j r
  obtain ⟨⟨y,a⟩,f⟩ := d j r
  exact ⟨⟨_,h.right (m _) a,a⟩,fun _ _ t => f _ t⟩

theorem insideDef.point (h : SharpActualInnerZF V I) (e : stepExpressed V I p B) (i j : Nat) :
    insideDef V I p (fun s => insidePoint V I B (s i) (s j)) := by
  unfold insidePoint
  apply insideDef.exists
  exact (insideDef.stock h e (i+1) 0).both (insideDef.rule h e (i+1) 0 (j+1))

theorem insideDef.ordinal (h : SharpActualInnerZF V I) (p : V.obj) (i : Nat) :
    insideDef V I p (fun s => V.Ordinal (s i)) := by
  have a : insideDef V I p (fun s => V.isTrans (s i) ∧
      (∀ x, V.mem x (s i) → V.isTrans x) ∧ ∀ x, V.mem x (s i) → ∀ y, V.mem y (s i) →
        x = y ∨ V.mem x y ∨ V.mem y x) := by
    unfold Sets.isTrans
    repeat first | apply insideDef.both | apply insideDef.allMem h | apply insideDef.mem | apply insideDef.eq | apply insideDef.either
  exact a.congr fun _ _ =>
    ⟨fun w => ⟨w.1,w.2.1,fun x y r t => w.2.2 x r y t⟩,
      fun w => ⟨w.1,w.2.1,fun x r y t => w.2.2 x y r t⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
