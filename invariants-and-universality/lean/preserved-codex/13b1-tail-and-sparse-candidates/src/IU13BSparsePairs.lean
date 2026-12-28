import IU13BSparseCheck
import IU13BSparseValues

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

theorem pair (w : Visible ι I G) (m : p ∈ G) (x y : M.obj) :
    interpret N I (ι.j (rawPairName M p x y)) =
      N.pair (interpret N I (ι.j x)) (interpret N I (ι.j y)) := by
  apply N.laws.ext
  intro z
  rw [visible_members w,N.laws.pair_spec]
  constructor
  · rintro ⟨a,⟨q,_,s⟩,rfl⟩
    rcases (M.laws.pair_spec _ _ _).mp s with u|u
    · exact .inl (congrArg (fun v => interpret N I (ι.j v)) (ordered_inj (M := M) u).1)
    exact .inr (congrArg (fun v => interpret N I (ι.j v)) (ordered_inj (M := M) u).1)
  rintro (rfl|rfl)
  · exact ⟨x,⟨p,m,(M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,rfl⟩
  exact ⟨y,⟨p,m,(M.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,rfl⟩

theorem tuple (w : Visible ι I G) (m : p ∈ G) (x y : M.obj) :
    interpret N I (ι.j (rawOrderedName M p x y)) =
      N.ordered (interpret N I (ι.j x)) (interpret N I (ι.j y)) := by
  unfold rawOrderedName
  rw [pair w m,pair w m,pair w m]
  rfl

def Evaluated (ι : Inclusion M N) (I : N.obj) (yes : Bool) (r K f U b x y : M.obj) :=
  let read := fun i => interpret N I (ι.j i)
  N.mem (read r) (read K) ∧ N.atPair (read f) (ι.j x) (ι.j y) ∧
    sign yes (N.atPair (read U) (read b) (ι.j x))

theorem evaluate (h : Local M C E D G) (w : Visible ι I G)
    (m : t ∈ G) {yes : Bool} (l : Evidence M yes C E D r K f U b x y t) :
    Evaluated ι I yes r K f U b x y := by
  obtain ⟨u,v,p,_,_,hu,hv,i,s,rfl,rfl,a,d,e⟩ := l
  have hp := h.up _ m _ s
  have z := yes_value h w m d
  have o := signed_value h w m e
  rw [tuple w hp,label w m i hu,label w m i hv] at z
  rw [tuple w hp,label w m i hu] at o
  exact ⟨yes_value h w m a,z,o⟩

end IU13B1.Sparse
