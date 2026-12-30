import B2MoveLabels
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

def parameterMode (c : Nat → Bool) : Nat → Bool
  | 0 | 1 | 2 => false
  | n+3 => c n

def frameTest (c : Nat → Bool) (i : Nat) := labelSlot i (parameterMode c i)

def validLift (V : ZFCModel.{0}) (B C : V.obj) (c : Nat → Bool) (s w : Nat → V.obj) :=
  ∀ i, sharpLiteralConstructible V B (w i) ∧ properLabel V B C (s i) (w i) (c i)

theorem validLift.exists (c : Nat → Bool)
    (pc : sharpLiteralConstructible V B M.carrier) (sc : ∀ n, sharpLiteralConstructible V B (s n)) :
    ∃ w, validLift V B M.carrier c s w := by
  choose w h using fun i => properLabel.exists (c i) pc (sc i)
  exact ⟨w,h⟩

theorem validLift.frame {c : Nat → Bool} {w : Nat → V.obj} {p : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (pv : O.valid p) (sc : ∀ n, sharpLiteralConstructible V B (s n))
    (h : validLift V B M.carrier c s w) :
    ∀ i, sharpLiteralConstructible V B (sharpForceFrame M p w i) ∧
      sharpSat V B (push (sharpForceFrame M p w i) (sharpForceFrame M p s)) (frameTest c i) := by
  intro i
  have mc := sharpMarkedFrame_in M pc lc pv sc
  have a := sharpMarkedFrame_in M pc lc pv (fun j => (h j).1) i
  refine ⟨a,(labelSlot.iff _ _ mc a).mpr ?_⟩
  rcases i with _|_|_|n
  · rfl
  · rfl
  · rfl
  exact (h n).2

theorem unframe {c : Nat → Bool} {w : Nat → V.obj} {p : V.obj}
    (mc : ∀ n, sharpLiteralConstructible V B (sharpForceFrame M p s n))
    (e : ∀ i, sharpLiteralConstructible V B (w i) ∧
      sharpSat V B (push (w i) (sharpForceFrame M p s)) (frameTest c i)) :
    ∃ v, validLift V B M.carrier c s v ∧ w = sharpForceFrame M p v := by
  have q (i : Nat) := (labelSlot.iff i (parameterMode c i) mc (e i).1).mp (e i).2
  refine ⟨fun n => w (n+3),fun n => ⟨(e _).1,q (n+3)⟩,?_⟩
  funext i
  rcases i with _|_|_|n
  · exact q 0
  · exact q 1
  · exact q 2
  rfl

theorem validLift.force {c : Nat → Bool} {w : Nat → V.obj} {p : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (pv : O.valid p) (sc : ∀ n, sharpLiteralConstructible V B (s n))
    (tc : ∀ n, sharpLiteralConstructible V B (t n))
    (h : validLift V B M.carrier c s w)
    (eq : sharpSame V B (sharpForceFrame M p s) (sharpForceFrame M p t))
    {φ : Formula} (f : sharpMarkedForces O B w φ p) :
    ∃ v, validLift V B M.carrier c t v ∧ sharpMarkedForces O B v φ p := by
  obtain ⟨u,a⟩ := validLift.exists c pc tc
  have q := (sharp_sat_force_compile M pc lc φ w (fun i => (h i).1) p pv).mpr f
  obtain ⟨r,d,k⟩ := eq.transfer _ _ _ (h.frame pc lc pv sc)
    (fun i => ⟨_,a.frame pc lc pv tc i⟩) q
  obtain ⟨v,l,rfl⟩ := unframe (sharpMarkedFrame_in M pc lc pv tc) d
  exact ⟨_,l,(sharp_sat_force_compile M pc lc φ v (fun i => (l i).1) p pv).mp k⟩

end IU13B2.Dyadic.InternalTree.Loom
