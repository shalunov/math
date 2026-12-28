import StripSupport1634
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

abbrev Reads (V : ZFCModel.{0}) (G : Set V.obj) (T j : V.obj) :=
  ∃ p ∈ G, V.atPair T j p

abbrev Apart (s : Grid V) (T j p : V.obj) := ∀ q, V.atPair T j q →
  ¬ ∃ r, V.mem r s.C ∧ V.sub p r ∧ V.sub q r

theorem apart_no (g : Generic s.order G) (hp : p ∈ G) (f : s.Apart T j p) :
    ¬Reads V G T j := by
  rintro ⟨q,hq,t⟩
  obtain ⟨_,_,a,b⟩ := g.directed _ hp _ hq
  exact f _ t ⟨_,(s.cond _).mpr a.1,a.2.2,b.2.2⟩

theorem disjoint (a : s.order.valid p) (v : V.sub T s.Y)
    (m : ∀ q, Refines s.order q p → ¬Hit s.order T j q) : s.Apart T j p := by
  rintro q h ⟨r,f,k,l⟩
  have u := (s.cond _).mp f
  exact m r ⟨u,a,k⟩ ⟨q,h,u,valid_entry v h,l⟩

theorem complement (g : Generic s.order G) (d : s.Banks i B) (b : V.mem T B) :
    ∃ U, V.mem U B ∧ ∀ j, V.mem j V.omegaOne → (Reads V G U j ↔ ¬Reads V G T j) := by
  obtain ⟨v,D,k,l⟩ := (d _).mp b
  obtain ⟨U,u⟩ := V.defineRel V.omegaOne s.C (fun j p =>
    s.Apart T j p ∧ (V.mem j D ∨ ¬Uses V p (s.addr i j))) (by unfold Uses;cells1634)
  have w : V.sub U s.Y := fun _ h => (s.forms _).mpr (u.1 _ h)
  have t : s.Quiet i U := by
    refine ⟨_,k,?_⟩
    intro j p hj e f
    have m := (s.cond _).mpr (valid_entry w e)
    exact ((u.2 _ _ hj m).mp e).2.resolve_right (fun a => a f)
  refine ⟨U,(d _).mpr ⟨w,t⟩,?_⟩
  intro j hj
  constructor
  · rintro ⟨p,hp,z⟩
    exact apart_no g hp ((u.2 _ _ hj ((s.cond _).mpr (g.valid _ hp))).mp z).1
  intro no
  obtain ⟨p,hp,a|a⟩ := ground_decides s.code g (R:=Hit s.order T j)
    (hitDP s.code (DF.const _ _) (DF.const _ _) (DF.input _))
  · obtain ⟨q,hq,m⟩ := a
    exact (no ⟨_,g.weaker _ hp _ m,hq⟩).elim
  have y := disjoint (g.valid _ hp) v a
  by_cases r : V.mem j D
  · exact ⟨_,hp,(u.2 _ _ hj ((s.cond _).mpr (g.valid _ hp))).mpr ⟨y,.inl r⟩⟩
  obtain ⟨q,z,hq,e⟩ := erase (g.valid _ hp) (s.addr i j)
  refine ⟨_,g.weaker _ hp _ z,(u.2 _ _ hj ((s.cond _).mpr z.2.1)).mpr ⟨?_,.inr hq⟩⟩
  rintro t f ⟨w,hw,o,n⟩
  have a := (s.cond _).mp hw
  obtain ⟨_,c,b⟩ := e t (fun h => r (l _ _ hj f h))
    ⟨w,⟨a,z.2.1,o⟩,a,valid_entry v f,n⟩
  exact y _ f ⟨_,(s.cond _).mpr c.1,c.2.2,b.2.2⟩

end Grid
end Strip
end
end IU1634.Native
