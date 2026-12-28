import NativeBooksRead1634

/-! Upper bound for the continuum after a countably closed preparation
and a finite Cohen grid. The same proof handles the reverse product. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

noncomputable section
variable {V : ZFCModel.{0}} {P Q R : Poset V} {G : Set V.obj} {K k A Y o u X : V.obj}

def OrderSize (Q : Poset V) (K : V.obj) :=
  ∃ C, (∀ q, V.mem q C ↔ Q.valid q) ∧ V.AtMost C K

theorem grid_size (ik : V.InfiniteCard K) (s : V.AtMost X K) :
    OrderSize (add V X V.omega) K := by
  obtain ⟨Z,z⟩ := V.cartesian X V.two
  obtain ⟨F,t,b⟩ := finite_subsets ik (product_low z ik s (bit_bound ik))
  obtain ⟨T,_,d,_⟩ := add_coded V X V.omega
  refine ⟨T,d,IU16410.ZFCModel.trans (sub_bound ?_) t⟩
  intro q hq
  obtain ⟨D,l,⟨_,h,j⟩,m⟩ := (d _).mp hq
  refine (b _).mpr ⟨?_,finite_of_le (IU16410.ZFCModel.trans (graph_size m) j) h⟩
  intro t ht
  obtain ⟨i,hi,rfl⟩ := m.1 _ ht
  exact (z _).mpr ⟨_,_,l _ hi,(m.2 _ hi).1,rfl⟩

theorem unit_size (V : ZFCModel.{0}) {K : V.obj} (ik : V.InfiniteCard K) : OrderSize (unitOrder V) K :=
  ⟨V.singleton V.empty,fun _ => Iff.rfl,finite_low (V.finite_single _) ik⟩

theorem add_top (V : ZFCModel.{0}) {k : V.obj} (X : V.obj) (h : V.mem V.empty k) :
    Top (add V X k) V.empty :=
  ⟨zero_valid h X,fun _ j => ⟨j,zero_valid h X,fun _ m => (V.laws.empty_spec _ m).elim⟩⟩

theorem product_upper (c : Coded V P) (d : Coded V Q) (e : Coded V R)
    (w : Boxed P Q R) (cl : Closed P) (cc : Chain Q V.omega) (hu : Top P u)
    (ik : V.InfiniteCard k) (iK : V.InfiniteCard K) (power : V.Equinum (V.power k) K)
    (s : OrderSize Q K) (g : Generic R G) (h : o ∈ G) (z : (carrier e g o).ZFC) :
    (carrier e g o).AtMost ((carrier e g o).power (carrier e g o).omega) (inc g o K) := by
  obtain ⟨T,t,l⟩ := s
  obtain ⟨U,f⟩ := V.cartesian V.omega T
  have ee := e
  obtain ⟨W,_,b,_⟩ := ee
  obtain ⟨Z,y⟩ := V.cartesian V.omega W
  let F := fun a => V.ordered (π₀ V a) (w.pack u (π₁ V a))
  have df : InternalFn V F := fun i => (fieldDF V false i).ordered
    (w.internal (DF.const _ u) (fieldDF V true i))
  obtain ⟨Y,a,sz⟩ := image_sub df U Z (by
    intro x hx
    obtain ⟨v,q,hv,hq,rfl⟩ := (f _).mp hx
    simp only [F,π₀_pair,π₁_pair]
    exact (y _).mpr ⟨_,_,hv,(b _).mpr (w.valid hu.1 ((t _).mp hq)),rfl⟩)
  have le := IU16410.ZFCModel.trans sz (product_low f iK (sub_bound (inf_sub iK)) l)
  obtain ⟨B,bank,count⟩ := small_universe ik iK power le
  have keep (x q) (hx : V.mem x V.omega) (hq : Q.valid q) : V.atPair Y x (w.pack u q) :=
    (a _).mpr ⟨_,(f _).mpr ⟨x,q,hx,(t _).mpr hq,rfl⟩,by simp only [F,π₀_pair,π₁_pair]⟩
  apply bank_bound (A:=V.omega) e g h z count
  exact books_bank c d e w cl cc hu (V.refl_bound V.omega) keep g h z
    (fun _ i j => (bank _).mpr ⟨i,IU16410.ZFCModel.trans j (sub_bound (inf_sub ik))⟩)

theorem inf_one (V : ZFCModel.{0}) : V.InfiniteCard V.omegaOne :=
  ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩

theorem inf_two (V : ZFCModel.{0}) : V.InfiniteCard V.omegaTwo :=
  higher (inf_one V) V.laws.omegaTwo_spec

theorem prep_top (v : Scale V) : Top (prep v) V.empty :=
  add_top V _ (V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1)

theorem first_upper {v : Scale V} {D : Orders v} (a : D.Choices) :
    let E := carrier D.ground_codes.m₂ a.stage.left V.empty
    let W := carrier D.ground_codes.m₃ a.stage.full (V.ordered V.empty V.empty)
    E.AtMost (E.power E.omega) E.omegaOne ∧
      W.AtMost (W.power W.omega) (inc a.stage.full (V.ordered V.empty V.empty) v.c) := by
  have i := higher (inf_two V) v.third.1
  have hp := ((a.stage.factor _ _).mp a.top₃).1
  have k := first_scales a
  exact ⟨product_upper D.ground_codes.m₂ (unit_code V) _ (singleBox _) (add_closed V _)
      (unit_ccc V) (prep_top v) ⟨V.omega_card,.inl rfl⟩ (inf_one V) v.first
      (unit_size V (inf_one V)) _ hp k.1.1,
    product_upper D.ground_codes.m₂ D.ground_codes.last _ (directBox _ _) (add_closed V _)
      (real_ccc D).1 (prep_top v) (inf_two V) i v.third.2
      (grid_size i (product_low D.large i (V.refl_bound _) (sub_bound (inf_sub i)))) _ a.top₃ k.2.1⟩
end
end IU1634.Native
