import B2HighOrderedCode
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
variable {κ δ i j n m J E G d e w z : V.obj}

def highAgrees (V : ZFCModel.{0}) (w i n f g a b : V.obj) :=
  ∀ j x y, V.mem j w → V.atPair a j x → V.atPair b j y →
    (x = y ∧ V.mem x i) ∨ ∃ k, V.mem k n ∧ V.atPair f k x ∧ V.atPair g k y

theorem highAgrees.form (w i n f g a b : Nat) :
    sharpEMUniform (fun V s => highAgrees V (s w) (s i) (s n) (s f) (s g) (s a) (s b)) := by
  unfold highAgrees
  repeat first
    | apply sharpEMUniform.atPair
    | apply sharpEMUniform.atom
    | apply sharpEMUniform.equal
    | apply sharpEMUniform.both
    | apply sharpEMUniform.either
    | apply sharpEMUniform.imp
    | apply sharpEMUniform.some
    | apply sharpEMUniform.every

theorem highAgrees.read {g : V.obj}
    (r : V.Map f n J) (t : V.Map g n J) (h : V.Map a V.omega X) (l : V.Map b V.omega X) :
    highAgrees V V.omega i n f g a b ↔ tupleAssignment V i n f g a b := by
  constructor
  · intro p j w
    rcases p _ _ _ w (h.2 _ w).2 (l.2 _ w).2 with v|⟨k,m,u,v⟩
    · exact .inl v
    exact .inr ⟨k,m,(map_at r u).symm,(map_at t v).symm⟩
  intro p j x y w u v
  rw [← map_at h u,← map_at l v]
  rcases p _ w with z|⟨k,m,d,e⟩
  · exact .inl z
  exact .inr ⟨k,m,d.symm ▸ (r.2 _ m).2,e.symm ▸ (t.2 _ m).2⟩

end IU13B2.Dyadic.InternalTree.Loom
