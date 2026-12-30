import B2MoveMatrix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open StemCode Rise
variable {π A U D H L R Q K Z P F : V.obj}

def readMatrix : Formula :=
  sharpFEx (sharpFEx (sharpFAnd (sharpBOrdered 1 4 5).compile
    (sharpFAnd (sharpBOrdered 0 3 2).compile (sharpBAtPair 7 1 0).compile)))

def readProjection : Formula :=
  sharpFEx (sharpFAnd (.mem 0 3) (.all (.imp (.mem 0 4) readMatrix)))

variable {I : V.obj → Prop}

theorem inner_push {D : Type} {J : D → Prop} {w : Nat → D} {a : D}
    (s : ∀ i, J (w i)) (c : J a) : ∀ i, J (push a w i) := by
  intro i; cases i with | zero => exact c | succ j => exact s j

theorem SharpActualInnerZF.ordered (h : SharpActualInnerZF V I) (c : I a) (d : I b) :
    I (V.ordered a b) := h.pair _ _ (h.pair _ _ c c) (h.pair _ _ c d)

theorem readMatrix.iff (h : SharpActualInnerZF V I) (s : Nat → V.obj) (k : ∀ n, I (s n)) :
    sharpClassSat V.mem I s readMatrix ↔
      V.atPair (s 5) (V.ordered (s 2) (s 3)) (V.ordered (s 1) (s 0)) := by
  have read (a b) (u : I a) (v : I b) :=
    fun f : SharpBoundedFormula => f.absolute I h.transitive _ (inner_push (inner_push k u) v)
  unfold readMatrix
  simp only [sharp_sat_exist_class,sharp_sat_and_class]
  constructor
  · rintro ⟨a,u,b,v,m,n,p⟩
    have r : a = V.ordered (s 2) (s 3) :=
      (sharp_bordered_sat _ _ _ _).mp ((read a b u v _).mp m)
    have q : b = V.ordered (s 1) (s 0) :=
      (sharp_bordered_sat _ _ _ _).mp ((read a b u v _).mp n)
    have l : V.atPair (s 5) a b := (sharp_bat_pair_sat _ _ _ _).mp ((read a b u v _).mp p)
    rwa [r,q] at l
  intro p
  have u := h.ordered (k 2) (k 3)
  have v := h.ordered (k 1) (k 0)
  exact ⟨_,u,_,v,(read _ _ u v _).mpr ((sharp_bordered_sat _ _ _ _).mpr rfl),
    (read _ _ u v _).mpr ((sharp_bordered_sat _ _ _ _).mpr rfl),
    (read _ _ u v _).mpr ((sharp_bat_pair_sat _ _ _ _).mpr p)⟩

end IU13B2.Dyadic.InternalTree.Loom
