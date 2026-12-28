import FragHull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

def Piece (V : ZFCModel.{0}) (A p : V.obj) :=
  ∀ x y, V.mem x A → V.atPair p x y →
    (∀ u, V.mem u A → V.mem u x → ∃ v, V.atPair p u v) ∧
    (∀ v, V.mem v y ↔ ∃ u, V.mem u A ∧ V.mem u x ∧ V.atPair p u v)

def Value (V : ZFCModel.{0}) (A x y : V.obj) :=
  ∃ p, Piece V A p ∧ V.atPair p x y

theorem value_def (V : ZFCModel.{0}) (A x y : Nat) :
    V.D (fun s => Value V (s A) (s x) (s y)) := by
  unfold Value Piece
  int16410

theorem unique (m : V.mem x A) (u : Value V A x y) (v : Value V A x z) : y = z := by
  obtain ⟨p,h,b⟩ := u
  obtain ⟨q,k,d⟩ := v
  obtain ⟨B,t⟩ := V.cut A (push p (V.env q))
    (fun s => ∃ y z, V.atPair (s 1) (s 0) y ∧ V.atPair (s 2) (s 0) z ∧ y ≠ z)
    (by int16410)
  change ∀ i, V.mem i B ↔ V.mem i A ∧ ∃ y z, V.atPair p i y ∧ V.atPair q i z ∧ y ≠ z at t
  by_contra ne
  obtain ⟨i,hi,w⟩ := V.laws.foundation _ (nonempty_set ((t x).mpr ⟨m,y,z,b,d,ne⟩))
  obtain ⟨a,y',z',c,e,l⟩ := (t i).mp hi
  have H := h _ _ a c
  have K := k _ _ a e
  apply l
  apply V.laws.ext
  intro j
  rw [H.2,K.2]
  constructor
  · rintro ⟨r,f,g,b'⟩
    obtain ⟨s,n⟩ := K.1 r f g
    have eq : j = s := by
      by_contra o
      exact w r g ((t r).mpr ⟨f,j,s,b',n,o⟩)
    exact ⟨r,f,g,eq.symm ▸ n⟩
  rintro ⟨r,f,g,d'⟩
  obtain ⟨s,n⟩ := H.1 r f g
  have eq : s = j := by
    by_contra o
    exact w r g ((t r).mpr ⟨f,s,j,n,d',o⟩)
  exact ⟨r,f,g,eq ▸ n⟩

theorem value_children (m : V.mem x A) (u : Value V A x y) :
    (∀ i, V.mem i A → V.mem i x → ∃ j, Value V A i j) ∧
    (∀ j, V.mem j y ↔ ∃ i, V.mem i A ∧ V.mem i x ∧ Value V A i j) := by
  obtain ⟨p,h,b⟩ := u
  obtain ⟨e,w⟩ := h _ _ m b
  constructor
  · intro i c d
    obtain ⟨j,a⟩ := e _ c d
    exact ⟨j,p,h,a⟩
  intro j
  rw [w]
  constructor
  · exact fun ⟨i,c,d,f⟩ => ⟨i,c,d,p,h,f⟩
  rintro ⟨i,c,d,f⟩
  obtain ⟨l,r⟩ := e _ c d
  have eq := unique c (y := l) ⟨p,h,r⟩ f
  exact ⟨i,c,d,eq ▸ r⟩

end IU13B2.Dyadic.Fragment
