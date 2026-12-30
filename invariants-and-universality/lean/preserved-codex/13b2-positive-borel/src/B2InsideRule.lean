import B2InsideAtoms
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

def stepExpressed (V : ZFCModel.{0}) (I : V.obj → Prop) (p A : V.obj) :=
  ∀ i j, insideDef V I p (fun s => sharpMarkedDefBase V A (s i) (s j))

theorem SharpActualInnerZF.right (h : SharpActualInnerZF V I) (w : I F) (d : V.atPair F i x) :
    I x := by
  have pair := h.transitive F (V.ordered i x) w d
  have u := (h.pairFields pair).2
  exact (h.pairFields u).2

theorem insideDef.rule (h : SharpActualInnerZF V I) (e : stepExpressed V I p B)
    (i g z : Nat) :
    insideDef V I p (fun s => relativeHistoryRule V (sharpMarkedDefBase V B) (s i) (s g) (s z)) := by
  have a : insideDef V I p (fun s =>
      (∀ b, V.mem b (s i) → ∀ y, I y → s i = V.succ b → V.atPair (s g) b y →
        sharpMarkedDefBase V B y (s z)) ∧
      ((¬ ∃ b, V.mem b (s i) ∧ s i = V.succ b) →
        ∀ u, I u → (V.mem u (s z) ↔ ∃ b, V.mem b (s i) ∧ ∃ y, I y ∧ V.atPair (s g) b y ∧ V.mem u y))) := by
    repeat first | apply insideDef.both | apply insideDef.iff | apply insideDef.neg | apply insideDef.allMem h | apply insideDef.someMem h | apply insideDef.exists | apply insideDef.forall | apply insideDef.imp | apply insideDef.mem | apply insideDef.succ h | apply insideDef.pair h | apply e
  refine a.congr ?_
  intro s m
  constructor
  · rintro ⟨c,l⟩
    refine ⟨fun b y u d t => c b u y (h.right (m _) t) d t,?_⟩
    intro lim u
    constructor
    · intro uz
      obtain ⟨b,bm,y,_,t,d⟩ := (l lim u (h.transitive _ _ (m _) uz)).mp uz
      exact ⟨b,y,bm,t,d⟩
    rintro ⟨b,y,bm,t,d⟩
    have hy := h.right (m _) t
    exact (l lim u (h.transitive _ _ hy d)).mpr ⟨b,bm,y,hy,t,d⟩
  rintro ⟨c,l⟩
  refine ⟨fun b u y _ d t => c b y u d t,?_⟩
  intro lim u _
  refine (l lim u).trans ?_
  exact ⟨fun ⟨b,y,bm,t,d⟩ => ⟨b,bm,y,h.right (m _) t,t,d⟩,
    fun ⟨b,bm,y,_,t,d⟩ => ⟨b,y,bm,t,d⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
