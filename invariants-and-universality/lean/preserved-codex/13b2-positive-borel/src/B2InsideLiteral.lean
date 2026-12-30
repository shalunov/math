import B2InsideAdvance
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

theorem insidePoint.read (h : SharpActualInnerZF V I) (ip : I p)
    (e : stepExpressed V I p B) (cl : stepClosed V I B) :
    ∃ d : Formula, ∀ z, insidePredicate V.mem I p d z ↔ sharpLiteralConstructible V B z := by
  have a : insideDef V I p (fun s => ∃ i, I i ∧ V.Ordinal i ∧ ∃ y, I y ∧
      insidePoint V I B i y ∧ V.mem (s 0) y) := by
    apply insideDef.exists
    apply insideDef.both
    · exact insideDef.ordinal h p 0
    apply insideDef.exists
    exact (insideDef.point h e 1 0).both (insideDef.mem V I p 2 0)
  obtain ⟨φ,b⟩ := a
  refine ⟨sharpRename flipHead φ,?_⟩
  intro z
  have eq (iz : I z) := (flipHead.truth (V := V) φ (V.env p) p z I).trans
    (b _ (inner_push (w := V.env p) (fun _ => ip) iz))
  have ep : push p (V.env p) = (fun _ => p) := by funext n; cases n <;> rfl
  simp only [ep] at eq
  constructor
  · rintro ⟨iz,c⟩
    obtain ⟨i,_,o,y,_,r,m⟩ := (eq iz).mp c
    obtain ⟨x,t⟩ := sharp_marked_stage_exists V B i o
    exact ⟨i,x,o,t,r.correct o t ▸ m⟩
  rintro ⟨i,x,o,t,m⟩
  obtain ⟨y,iy,r⟩ := insidePoint.total h ip e cl o
  have zy : V.mem z y := (r.correct o t).symm ▸ m
  have iz := h.transitive _ _ iy zy
  exact ⟨iz,(eq iz).mpr ⟨i,h.ordinals _ o,o,y,iy,r,zy⟩⟩

theorem marked_class_from_step {J P : V.obj → Prop}
    (h : SharpActualInnerZF V I) (w : forcingTail V I J P γ)
    (ip : I p) (u : P p) (a : P B) (e : stepExpressed V I p B)
    (cl : stepClosed V I B) (o : V.Ordinal γ) (sub : V.sub B γ) :
    forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) γ := by
  obtain ⟨d,r⟩ := insidePoint.read h ip e cl
  exact w.literal u a o sub d r

end IU13B2.Dyadic.InternalTree.Loom
