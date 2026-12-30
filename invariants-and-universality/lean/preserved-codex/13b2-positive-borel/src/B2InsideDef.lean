import B2MoveJoint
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

def insideDef (V : ZFCModel.{0}) (I : V.obj → Prop) (p : V.obj) (P : (Nat → V.obj) → Prop) :=
  ∃ d : Formula, ∀ s : Nat → V.obj, (∀ i, I (s i)) → (sharpClassSat V.mem I (push p s) d ↔ P s)

theorem insideDef.imp (a : insideDef V I p P) (b : insideDef V I p Q) :
    insideDef V I p (fun s => P s → Q s) := by
  obtain ⟨d,h⟩ := a
  obtain ⟨e,k⟩ := b
  exact ⟨.imp d e,fun s c => imp_congr (h s c) (k s c)⟩

theorem insideDef.both (a : insideDef V I p P) (b : insideDef V I p Q) :
    insideDef V I p (fun s => P s ∧ Q s) := by
  obtain ⟨d,h⟩ := a
  obtain ⟨e,k⟩ := b
  exact ⟨sharpFAnd d e,fun s c => (sharp_sat_and_class _ _ _ _ _).trans
    (and_congr (h s c) (k s c))⟩

theorem insideDef.iff (a : insideDef V I p P) (b : insideDef V I p Q) :
    insideDef V I p (fun s => P s ↔ Q s) := by
  obtain ⟨d,h⟩ := (a.imp b).both (b.imp a)
  exact ⟨d,fun s c => (h s c).trans ⟨fun r => ⟨r.1,r.2⟩,fun r => ⟨r.mp,r.mpr⟩⟩⟩

theorem insideDef.neg (a : insideDef V I p P) : insideDef V I p (fun s => ¬P s) := by
  exact a.imp (Q := fun _ => False) ⟨.bot,fun _ _ => Iff.rfl⟩

theorem insideDef.either (a : insideDef V I p P) (b : insideDef V I p Q) :
    insideDef V I p (fun s => P s ∨ Q s) := by
  obtain ⟨d,h⟩ := a.neg.imp b
  exact ⟨d,fun s c => (h s c).trans (by tauto)⟩

def flipHead := push 1 (push 0 (fun i => i+2))

theorem flipHead.truth (d : Formula) (s : Nat → V.obj) (p x : V.obj) (I : V.obj → Prop) :
    sharpClassSat V.mem I (push x (push p s)) (sharpRename flipHead d) ↔
    sharpClassSat V.mem I (push p (push x s)) d := by
  have eq : push x (push p s) ∘ flipHead = push p (push x s) := by
    funext i; rcases i with _|_|i <;> rfl
  exact (sharp_class_rename _ _ _ _ _).trans (by rw [eq])

theorem insideDef.exists (d : insideDef V I p (fun s => R (fun i => s (i+1)) (s 0))) :
    insideDef V I p (fun s => ∃ x, I x ∧ R s x) := by
  obtain ⟨φ,h⟩ := d
  refine ⟨sharpFEx (sharpRename flipHead φ),fun s c => (sharp_sat_exist_class _ _ _ _).trans ?_⟩
  exact exists_congr fun x => and_congr_right fun ix =>
    (flipHead.truth (V := V) _ _ _ _ _).trans (h _ (inner_push c ix))

theorem insideDef.forall (d : insideDef V I p (fun s => R (fun i => s (i+1)) (s 0))) :
    insideDef V I p (fun s => ∀ x, I x → R s x) := by
  obtain ⟨φ,h⟩ := d
  refine ⟨.all (sharpRename flipHead φ),fun s c => ?_⟩
  exact forall_congr' fun x => forall_congr' fun ix =>
    (flipHead.truth (V := V) _ _ _ _ _).trans (h _ (inner_push c ix))

end IU13B2.Dyadic.InternalTree.Loom
