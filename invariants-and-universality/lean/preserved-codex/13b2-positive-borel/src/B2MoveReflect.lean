import B2MoveRelativize
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

def classElementary {D : Type} (e : D → D → Prop) (I J : D → Prop) :=
  (∀ x, I x → J x) ∧ ∀ s : Nat → D, (∀ n, I (s n)) → ∀ φ : Formula,
    sharpClassSat e I s φ ↔ sharpClassSat e J s φ

def pullNameSlot : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 0
  | n+4 => n+4

theorem force_body_equation (M : Presentation O) (p x : V.obj) (s : Nat → V.obj) :
    push x (sharpForceFrame M p s) ∘ pullNameSlot = sharpForceFrame M p (push x s) := by
  funext i
  rcases i with _|_|_|_|i <;> rfl

variable {D : V.obj → Prop}

theorem classElementary.reflect_forced (h : classElementary V.mem D (sharpLiteralConstructible V B))
    (pc : D M.carrier) (lc : D M.edges) (p : V.obj) (pv : O.valid p) (ps : D p)
    (sc : ∀ i, D (s i)) (φ : Formula) (a : sharpLiteralConstructible V B x)
    (w : sharpMarkedForces O B (push x s) φ p) :
    ∃ y, D y ∧ sharpMarkedForces O B (push y s) φ p := by
  let frame := sharpForceFrame M p s
  let body := sharpRename pullNameSlot (sharpForceSyntax φ)
  have small (i) : D (frame i) := by
    rcases i with _|_|_|i
    · exact ps
    · exact pc
    · exact lc
    exact sc i
  have eq (z) (zc : sharpLiteralConstructible V B z) :
      sharpSat V B (push z frame) body ↔ sharpMarkedForces O B (push z s) φ p := by
    have r := sharp_class_rename V.mem (sharpLiteralConstructible V B)
      (sharpForceSyntax φ) pullNameSlot (push z frame)
    unfold frame at r
    rw [force_body_equation] at r
    exact r.trans (sharp_sat_force_compile M (h.1 _ pc) (h.1 _ lc) _ _
      (by intro i; cases i with | zero => exact zc | succ i => exact h.1 _ (sc i)) p pv)
  have inside := (h.2 frame small (sharpFEx body)).mpr
    ((sharp_sat_exist frame body).mpr ⟨x,a,(eq _ a).mpr w⟩)
  obtain ⟨y,d,t⟩ := (sharp_sat_exist_class _ _ _ _).mp inside
  have ns (i) : D (push y frame i) := by
    cases i with | zero => exact d | succ i => exact small i
  exact ⟨y,d,(eq _ (h.1 _ d)).mp ((h.2 _ ns body).mp t)⟩

end IU13B2.Dyadic.InternalTree.Loom
