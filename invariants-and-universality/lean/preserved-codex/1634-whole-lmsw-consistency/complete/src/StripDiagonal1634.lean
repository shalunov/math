import StripComplement1634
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

abbrev Signal (s : Grid V) (G : Set V.obj) (i j : V.obj) :=
  ∃ p ∈ G, V.atPair p (s.addr i j) V.one

def Mismatch (s : Grid V) (T i p : V.obj) :=
  ∃ j, V.mem j V.omegaOne ∧
    ((V.atPair p (s.addr i j) V.one ∧ s.Apart T j p) ∨
     (V.atPair p (s.addr i j) V.empty ∧ ∃ q, V.atPair T j q ∧ V.sub q p))

theorem mismatch (a : s.order.valid p) (hi : V.mem i V.omegaTwo)
    (d : s.Banks i B) (u : V.mem T B) : ∃ r, Refines s.order r p ∧ s.Mismatch T i r := by
  obtain ⟨v,D,b,l⟩ := (d _).mp u
  obtain ⟨W,w,f⟩ := image_sub (fieldDF V false) p s.X (by
    intro t ht
    obtain ⟨_,j,_,m⟩ := id a
    obtain ⟨x,hx,rfl⟩ := m.1 _ ht
    simpa only [π₀_pair] using j _ hx)
  obtain ⟨H,k,y⟩ := few hi (IU16410.ZFCModel.trans f (support a)) s
  obtain ⟨j,hj,ne⟩ := gap V.laws.omegaOne_spec (join_bound (omegaInf V) b k)
  rw [join_iff,not_or] at ne
  have free : ¬Uses V p (s.addr i j) := by
    rintro ⟨t,ht⟩
    exact ne.2 (y _ hj ((w _).mpr ⟨_,ht,π₀_pair _ _ _⟩))
  have addr := s.point hi hj
  by_cases yes : ∃ r, Refines s.order r p ∧ Hit s.order T j r
  · obtain ⟨r,e,q,g,z⟩ := yes
    have m : V.sub (join V p q) r :=
      fun _ h => ((join_iff _ _ _ _).mp h).elim (e.2.2 _) (z.2.2 _)
    have free' : ¬Uses V (join V p q) (s.addr i j) := by
      rintro ⟨v,h⟩
      rcases (join_iff _ _ _ _).mp h with t|t
      · exact free ⟨_,t⟩
      exact ne.1 (l _ _ hj g ⟨_,t⟩)
    obtain ⟨t,h,f⟩ := setbit (restrict e.1 m) addr free' (two_tags V).1
    exact ⟨_,⟨h.1,a,fun _ w => h.2.2 _ ((join_iff _ _ _ _).mpr (.inl w))⟩,j,hj,
      .inr ⟨f,_,g,fun _ w => h.2.2 _ ((join_iff _ _ _ _).mpr (.inr w))⟩⟩
  obtain ⟨t,h,f⟩ := setbit a addr free (two_tags V).2.1
  exact ⟨_,h,_,hj,.inl ⟨f,disjoint h.1 v (fun _ w k => yes ⟨_,w.trans h,k⟩)⟩⟩

theorem diagonal (g : Generic s.order G) (hi : V.mem i V.omegaTwo)
    (d : s.Banks i B) (u : V.mem T B) :
    ¬∀ j, V.mem j V.omegaOne → (s.Signal G i j ↔ Reads V G T j) := by
  intro h
  have t : DP (singleC V) (s.Mismatch T i) := by unfold Mismatch; cells1634
  obtain ⟨o,ho⟩ := g.nonempty
  obtain ⟨p,hp,j,hj,m⟩ := g.meet_below ho (ground_decides s.code g t)
    (fun _ e => mismatch e.1 hi d u)
  rcases m with ⟨b,r⟩|⟨b,q,f,l⟩
  · exact apart_no g hp r ((h _ hj).mp ⟨_,hp,b⟩)
  have c := valid_entry ((d _).mp u).1 f
  obtain ⟨r,hr,z⟩ := (h _ hj).mpr ⟨_,g.weaker _ hp _ ⟨g.valid _ hp,c,l⟩,f⟩
  obtain ⟨_,_,a,e⟩ := g.directed _ hp _ hr
  obtain ⟨_,_,_,m⟩ := a.1
  exact (two_tags V).2.2 ((map_at m (a.2.2 _ b)).symm.trans (map_at m (e.2.2 _ z)))

end Grid
end Strip
end
end IU1634.Native
