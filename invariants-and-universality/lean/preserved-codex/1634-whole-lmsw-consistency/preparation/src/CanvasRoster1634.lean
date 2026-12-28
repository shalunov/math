import CanvasRaw1634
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

theorem edges_bound (e : Edges V A B R) (a : V.AtMost A V.omega) (b : V.AtMost B V.omega) :
    V.AtMost R V.omega := by
  obtain ⟨P,m⟩ := V.cartesian A B
  exact IU16410.ZFCModel.trans (sub_bound (fun _ h => (m _).mpr (e _ h))) (product_low m (omegaInf V) a b)

theorem raw_set (n : V.Next V.omegaTwo T) (w : V.Equinum (V.power V.omegaTwo) T) (R : V.obj) :
    ∃ X, V.AtMost X T ∧ ∀ p, V.mem p X ↔ Raw V T R p := by
  have i := inf_two V
  have j := higher i n
  have a := sub_bound (inf_sub i)
  obtain ⟨M,m,u⟩ := small_universe i j w (V.refl_bound T)
  obtain ⟨Z,z⟩ := V.cartesian T T
  obtain ⟨P,k,l⟩ := small_universe i j w (square j z)
  obtain ⟨I,t⟩ := V.cartesian M M
  obtain ⟨J,s⟩ := V.cartesian P P
  obtain ⟨Y,y⟩ := V.cartesian I J
  obtain ⟨X,x⟩ := V.defineSet Y (Raw V T R) (rawDP V T R (DF.input _) (DF.input _) (DF.input _))
  have low := product_low y j (product_low t j u u) (product_low s j l l)
  refine ⟨X,IU16410.ZFCModel.trans (sub_bound (fun _ h => ((x _).mp h).1)) low,?_⟩
  intro p
  rw [x]
  apply and_iff_right_of_imp
  intro h
  obtain ⟨eq,⟨st,ss⟩,⟨vt,vs⟩,r,_,e⟩ := h
  have vb := fun u hu => n.1.1.1 _ n.2.1 u (vt _ hu)
  have test {A B W} (g : Edges V A B W) (q : V.sub A T) (l : V.sub B T)
      (sa : V.AtMost A V.omega) (sb : V.AtMost B V.omega) : V.mem W P := by
    refine (k _).mpr ⟨?_,IU16410.ZFCModel.trans (edges_bound g sa sb) a⟩
    intro u hu
    obtain ⟨_,_,f,j,eq⟩ := g _ hu
    exact (z _).mpr ⟨_,_,q _ f,l _ j,eq⟩
  exact (y _).mpr ⟨_,_,(t _).mpr ⟨_,_,(m _).mpr ⟨st,IU16410.ZFCModel.trans ss a⟩,
    (m _).mpr ⟨vb,IU16410.ZFCModel.trans vs a⟩,rfl⟩,
    (s _).mpr ⟨_,_,test r st vb ss vs,test e vb vb vs vs,rfl⟩,eq⟩

def Offers (V : ZFCModel.{0}) (F i k p : V.obj) := ∃ Y, V.atPair F Y i ∧ V.atPair Y k p

def Books (V : ZFCModel.{0}) (T X F : V.obj) :=
  ∀ Y, V.AtMost Y V.omegaTwo →
    (∀ t, V.mem t Y → ∃ x y p, V.mem x V.omegaTwo ∧ V.mem y V.omegaTwo ∧
      V.mem p X ∧ t = V.ordered (V.ordered x y) p) →
    ∃ i, V.mem i T ∧ ∀ k p, Offers V F i k p ↔ V.atPair Y k p

theorem books (n : V.Next V.omegaTwo T) (w : V.Equinum (V.power V.omegaTwo) T) (s : V.AtMost X T) :
    ∃ F, Books V T X F := by
  have i := inf_two V
  have j := higher i n
  have b := sub_bound (n.1.1.1 _ n.2.1)
  obtain ⟨B,r⟩ := V.cartesian V.omegaTwo V.omegaTwo
  obtain ⟨D,d⟩ := V.cartesian B X
  obtain ⟨Z,z,F,m,u⟩ := small_universe i j w (product_low d j (product_low r j b b) s)
  refine ⟨F,?_⟩
  intro Y l g
  have t : V.mem Y Z := by
    refine (z _).mpr ⟨?_,l⟩
    intro a ha
    obtain ⟨_,_,_,h,k,b,e⟩ := g _ ha
    exact (d _).mpr ⟨_,_,(r _).mpr ⟨_,_,h,k,rfl⟩,b,e⟩
  refine ⟨_,(m.2 _ t).1,?_⟩
  intro k p
  refine ⟨?_,fun h => ⟨_,(m.2 _ t).2,h⟩⟩
  rintro ⟨A,v,a⟩
  exact u _ _ (pair_domain m v).1 t (map_at m v) ▸ a

theorem colour (r : Rows V T R S) : ∃ W, V.Map W V.omegaTwo V.omegaTwo ∧
    ∀ z x, V.mem z V.omegaTwo → V.mem x V.omegaTwo → V.atPair S z x → V.ev W z = x := by
  obtain ⟨P,u⟩ := V.defineRel V.omegaTwo V.omegaTwo
    (fun z x => ∀ y, V.mem y V.omegaTwo → V.atPair S z y → x = y) (by slots1634)
  obtain ⟨W,m,l⟩ := select u (by
    intro z hz
    by_cases a : ∃ x, V.mem x V.omegaTwo ∧ V.atPair S z x
    · obtain ⟨x,h,f⟩ := a
      exact ⟨_,h,fun _ y e => r.unique _ _ _ hz h y f e⟩
    exact ⟨_,zero_two V,fun _ y e => (a ⟨_,y,e⟩).elim⟩)
  exact ⟨W,m,fun _ _ hz hx k => (ev_map m hz).trans (l _ hz _ hx k)⟩
end Canvas
end
end IU1634.Native
