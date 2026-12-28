import FragSlice
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

theorem count_map (m : V.Map p X Y) (c : Count V X) : Count V p := by
  obtain ⟨R,r⟩ := V.relate p X (V.env X)
    (fun s => ∃ y, s 0 = V.ordered (s 1) y) (by int16410)
  change V.Rel p X R (fun z i => ∃ y, z = V.ordered i y) at r
  refine ZFCModel.trans (disjoint_codes r ?_ ?_) c
  · intro z hz
    obtain ⟨i,hi,e⟩ := m.1 _ hz
    exact ⟨i,hi,_,e⟩
  rintro _ _ i a e _ ⟨y,rfl⟩ ⟨z,rfl⟩
  exact congrArg (V.ordered i) ((map_at m (x := i) (y := y) a).symm.trans (map_at m e))

namespace Slice
variable (u : Slice V H A T f l)
include u

theorem support (m : V.mem p (V.app f (pres V).carrier)) (h : V.atPair p x y) :
    V.mem x (V.app f (C V)) ∧ V.mem y (V.app f (C V)) := by
  obtain ⟨a,b⟩ := u.entry.mp m
  obtain ⟨_,c,s,g⟩ := asMap b
  obtain ⟨i,j⟩ := u.d.unpack (u.d.hull.elements _ a (count_map g c) _ h)
  obtain ⟨e,k⟩ := pair_domain g h
  rw [u.d.graph.image u.tapes,u.d.graph.image u.tapes]
  exact ⟨⟨_,i,s _ e,u.d.real (s _ e) i⟩,_,j,k,u.d.real k j⟩

theorem meets (w : Walk V (V.app f (pres V).carrier) T p g)
    (a : V.mem B A) (k : DenseIn V (pres V).carrier B) : Visits V g B := by
  obtain ⟨i,m,n⟩ := w.meets _ (u.d.maps.1.2 _ a).1 (u.dense a k)
  exact ⟨_,m,((u.conditions k.1 a).mp n).2⟩

theorem resolves (w : Walk V (V.app f (pres V).carrier) T p g) :
    Resolves V g (V.app f (pres V).carrier) := by
  intro q m
  obtain ⟨a,b⟩ := u.entry.mp m
  obtain ⟨B,t,k⟩ := u.requirements.1 _ a b
  exact ⟨_,k,u.meets w t (decide_dense b k)⟩

theorem covers (w : Walk V (V.app f (pres V).carrier) T p g) :
    CoversRoster V g (V.app f (C V)) := by
  intro x m
  have b := (u.reals.mp m).2
  obtain ⟨B,t,k⟩ := u.requirements.2.1 _ (u.tapes_in m) b
  obtain ⟨E,y,z⟩ := hit_dense b
  have e : B = E := V.laws.ext B E (fun i => (k i).trans (y i).symm)
  subst E
  exact ⟨_,k,u.meets w t z⟩

end Slice

end IU13B2.Dyadic.Fragment
