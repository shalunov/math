import CanvasRosterRead1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace System
variable {g : System V}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}

structure Page (g : System V) (u : Generic g.full G) (o : V.obj) (f : u.Domain) (i : V.obj) : Prop where
  index : V.mem i g.T
  valid : ∀ k p, Offers V g.F i k p → g.full.valid p
  early : ∀ x, V.mem x V.omegaTwo → ∃ r, V.mem r V.omegaTwo ∧ g.Early i x r
  reads : ∀ x y, V.mem x V.omegaTwo → V.mem y V.omegaTwo →
    ((carrier (g.coded V.omegaTwo) u o).atPair f (inc u o x) (inc u o y) ↔
      ∃ p ∈ G, Offers V g.F i (V.ordered x y) p)

theorem page (u : Generic g.full G) (h : o ∈ G) (f : u.Domain) :
    ∃ i, g.Page u o f i := by
  let c := g.coded V.omegaTwo
  obtain ⟨C,_,v,_⟩ := id c
  obtain ⟨B,b⟩ := V.cartesian V.omegaTwo V.omegaTwo
  obtain ⟨Y,y⟩ := V.cartesian B C
  have a := inf_one V
  have t := inf_two V
  have cc : Chain g.full V.omegaTwo := fun A s => IU16410.ZFCModel.trans (g.chain _ s)
    (sub_bound (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1))
  have r := square t b
  obtain ⟨W,s,l,m⟩ := separated_table c u o f t cc r v y
  have w := anti_table cc t r v y s l
  obtain ⟨i,hi,j⟩ := g.table W w (by
    intro z hz
    obtain ⟨_,q,hb,hq,rfl⟩ := (y _).mp (s _ hz)
    obtain ⟨x,z,hx,hz2,rfl⟩ := (b _).mp hb
    exact ⟨_,_,_,hx,hz2,(g.tiles _).mpr ((v _).mp hq).1,rfl⟩)
  have valid (k p) (u : Offers V g.F i k p) : g.full.valid p := by
    obtain ⟨_,_,_,hp,e⟩ := (y _).mp (s _ ((j _ _).mp u))
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    exact (v _).mp hp
  refine ⟨i,hi,valid,?_,?_⟩
  · intro x hx
    obtain ⟨Z,z⟩ := V.cartesian (V.succ x) (V.succ x)
    obtain ⟨J,hJ⟩ := V.cartesian Z C
    obtain ⟨L,hL⟩ := V.defineSet J (fun p => V.mem p W) (by slots1634)
    have sx := Face.within_bound a V.laws.omegaTwo_spec hx
    have bound := anti_table g.chain a (product_low z a sx sx) v hJ
      (T:=L) (fun _ h => ((hL _).mp h).1)
      (fun _ _ p q => l _ _ ((hL _).mp p).2 ((hL _).mp q).2)
    have good (p) (m : V.mem p L) : g.full.valid (π₁ V p) := by
      obtain ⟨_,_,_,k,rfl⟩ := (hJ _).mp ((hL _).mp m).1
      rw [π₁_pair]
      exact (v _).mp k
    obtain ⟨U,y,d⟩ := fold (f:=fun t => vertices V (π₁ V t))
      (fun k => vtDF V (fieldDF V true k)) a bound (fun _ m =>
        IU16410.ZFCModel.trans (good _ m).1.2.2.1.2 (sub_bound (inf_sub a)))
    obtain ⟨r,hr,g'⟩ := regular a V.laws.omegaTwo_spec (X:=U) (by
      intro q hq
      obtain ⟨_,m,n⟩ := (d _).mp hq
      exact (good _ m).2.1 _ n) y
    refine ⟨r,hr,?_⟩
    intro a b p ha hb hp z' hz
    have hl := (hL _).mpr ⟨(hJ _).mpr ⟨_,_,(z _).mpr ⟨_,_,ha,hb,rfl⟩,
      (v _).mpr (valid _ _ hp),rfl⟩,(j _ _).mp hp⟩
    exact g' _ ((d _).mpr ⟨_,hl,by rw [π₁_pair];exact hz⟩)
  intro x y hx hy
  unfold IU16410.Sets.atPair
  rw [←inc_ordered c u h]
  refine (m _ ((b _).mpr ⟨_,_,hx,hy,rfl⟩)).trans ?_
  exact exists_congr fun p => and_congr_right fun _ => (j _ _).symm
end System
end Canvas
end
end IU1634.Native
