import StripDiagonal1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Strip
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)

variable {U I N D E M w i' j' : V.obj}
open Glass.System (assemble)
namespace Grid
variable {s : Grid V}

theorem bounded_errors (d : s.Banks i B) (u : V.sub U B) (b : V.AtMost U V.omega) :
    ∃ H, V.AtMost H V.omega ∧ ∀ T, V.mem T U → ∀ j p, V.mem j V.omegaOne →
      V.atPair T j p → Uses V p (s.addr i j) → V.mem j H := by
  obtain ⟨R,r⟩ := V.defineRel U V.omegaOne
    (fun T j => ∃ p, V.atPair T j p ∧ Uses V p (s.addr i j)) (by unfold Uses;cells1634)
  obtain ⟨H,f⟩ := V.defineSet V.omegaOne (fun j => ∃ T, V.mem T U ∧ V.atPair R T j)
    (by cells1634)
  refine ⟨_,?_,fun T t j p l e k => (f _).mpr ⟨l,_,t,(r.2 _ _ t l).mpr ⟨_,e,k⟩⟩⟩
  apply cover_bound (r:=R) (omegaInf V) b (fun _ h => ((f _).mp h).2)
  intro T ht S m
  obtain ⟨D,k,l⟩ := ((d _).mp (u _ ht)).2
  apply IU16410.ZFCModel.trans (sub_bound ?_) k
  intro j hj
  obtain ⟨q,w⟩ := (m _).mp hj
  have h := ((f _).mp q).1
  obtain ⟨p,x,y⟩ := (r.2 _ _ ht h).mp w
  exact l _ _ h x y

theorem mixture (g : Generic s.order G) (hi : V.mem i V.omegaTwo)
    (d : s.Banks i B) (u : V.sub U B) (b : V.AtMost U V.omega)
    (w : V.Product U s.C W) (r : V.sub R W) (m : V.AtMost R V.omega) :
    ∃ T, V.mem T B ∧ ∀ j, V.mem j V.omegaOne →
      (Reads V G T j ↔ ∃ A, V.mem A U ∧ Reads V G R A ∧ Reads V G A j) := by
  obtain ⟨H,k,l⟩ := bounded_errors d u b
  obtain ⟨Z,z,v⟩ := s.position_set (omegaInf V) m (by
    intro t ht
    obtain ⟨_,_,_,p,rfl⟩ := (w _).mp (r _ ht)
    rw [π₁_pair]
    exact (s.cond _).mp p)
  obtain ⟨D,j,t⟩ := few hi z s
  obtain ⟨T,f⟩ := V.defineRel V.omegaOne s.C (fun x a =>
    ∃ A p q, V.mem A U ∧ V.atPair R A p ∧ V.atPair A x q ∧
      ∀ e, V.mem e a ↔ V.mem e p ∨ V.mem e q) (by cells1634)
  have y : V.sub T s.Y := fun _ h => (s.forms _).mpr (f.1 _ h)
  have quiet : s.Quiet i T := by
    refine ⟨_,join_bound (omegaInf V) k j,?_⟩
    rintro x a hx e ⟨c,n⟩
    obtain ⟨A,p,q,i₀,hp,hq,o⟩ := (f.2 _ _ hx ((s.cond _).mpr (valid_entry y e))).mp e
    apply (join_iff _ _ _ _).mpr
    rcases (o _).mp n with n|n
    · apply Or.inr
      apply t _ hx
      apply v _ _ hp
      rw [π₁_pair]
      exact ⟨_,n⟩
    exact .inl (l _ i₀ _ _ hx hq ⟨_,n⟩)
  refine ⟨T,(d _).mpr ⟨y,quiet⟩,?_⟩
  intro x hx
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨A,p,q,i₀,hp,hq,o⟩ := (f.2 _ _ hx ((s.cond _).mpr (g.valid _ ha))).mp e
    have hq' := valid_entry ((d _).mp (u _ i₀)).1 hq
    obtain ⟨_,_,_,c,eq⟩ := (w _).mp (r _ hp)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    exact ⟨_,i₀,⟨_,g.weaker _ ha _ ⟨g.valid _ ha,(s.cond _).mp c,
      fun _ h => (o _).mpr (.inl h)⟩,hp⟩,_,g.weaker _ ha _ ⟨g.valid _ ha,hq',
      fun _ h => (o _).mpr (.inr h)⟩,hq⟩
  rintro ⟨A,i₀,⟨_,a,hp⟩,_,b,hq⟩
  have y := together g a b
  exact ⟨_,y,(f.2 _ _ hx ((s.cond _).mpr (g.valid _ y))).mpr ⟨_,_,_,i₀,hp,hq,
    fun _ => join_iff _ _ _ _⟩⟩

end Grid
end Strip
end
end IU1634.Native
