import FragCandidate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

namespace Read
open BinaryNames

def Live (V : ZFCModel.{0}) (F x y : V.obj) := ∃ p, V.mem p F ∧ V.atPair x y p

theorem falls (e : Live V F x y) : RawNameDescends V y x := by
  obtain ⟨p,_,a⟩ := e
  exact ⟨V.ordered y p,V.singleton y,a,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
    (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem stays (t : V.isTrans T) (a : V.mem x T) (e : Live V F x y) : V.mem y T := by
  obtain ⟨i,j,m,n,h⟩ := falls e
  exact t _ (t _ (t _ a _ m) _ n) _ h

def Run (V : ZFCModel.{0}) (T F g : V.obj) :=
  ∀ x y, V.mem x T → V.atPair g x y →
    (∀ z, Live V F x z → ∃ v, V.atPair g z v) ∧
    ∀ v, V.mem v y ↔ ∃ z, Live V F x z ∧ V.atPair g z v

def Gives (V : ZFCModel.{0}) (T F x y : V.obj) := ∃ g, Run V T F g ∧ V.atPair g x y

theorem gives_def (V : ZFCModel.{0}) (T F x y : Nat) :
    V.D (fun s => Gives V (s T) (s F) (s x) (s y)) := by
  unfold Gives Run Live
  int16410

theorem same (t : V.isTrans T) (m : V.mem x T) (a : Gives V T F x y) (b : Gives V T F x z) :
    y = z := by
  obtain ⟨g,h,e⟩ := a
  obtain ⟨f,k,w⟩ := b
  obtain ⟨B,d⟩ := V.cut T (push g (V.env f))
    (fun s => ∃ u v, V.atPair (s 1) (s 0) u ∧ V.atPair (s 2) (s 0) v ∧ u ≠ v) (by int16410)
  by_contra ne
  obtain ⟨i,hi,min⟩ := raw_name_minimal t (B := B) (fun _ u => ((d _).mp u).1)
    ⟨_,(d x).mpr ⟨m,y,z,e,w,ne⟩⟩
  obtain ⟨l,u,v,o,r,n⟩ := (d _).mp hi
  obtain ⟨a,b⟩ := h _ _ l o
  obtain ⟨c,q⟩ := k _ _ l r
  have child (j x y) (z : Live V F i j) (e : V.atPair g j x) (w : V.atPair f j y) : x = y :=
    Classical.byContradiction fun ne =>
      min _ ((d j).mpr ⟨stays t l z,x,y,e,w,ne⟩) (falls z)
  apply n
  apply V.laws.ext
  intro p
  rw [b,q]
  constructor
  · rintro ⟨j,z,y⟩
    obtain ⟨s,m⟩ := c _ z
    exact ⟨_,z,(child _ _ _ z y m).symm ▸ m⟩
  rintro ⟨j,z,y⟩
  obtain ⟨s,m⟩ := a _ z
  exact ⟨_,z,child _ _ _ z m y ▸ m⟩
end Read

end IU13B2.Dyadic.Fragment
