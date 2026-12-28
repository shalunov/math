import OrdinalRun1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}

def Ordered (V : ZFCModel.{0}) (R : V.obj → V.obj → Prop) (S : V.obj) :=
  ∀ x y, V.mem x S → V.mem y S → x = y ∨ R x y ∨ R y x

theorem ascent {R : V.obj → V.obj → Prop} (h : Internal2 V R)
    (a : V.Ordinal A) (s : V.AtMost A V.omegaOne)
    (step : ∀ S, V.sub S X → V.AtMost S V.omegaOne → Ordered V R S →
      ∃ y, V.mem y X ∧ ∀ x, V.mem x S → R x y) :
    ∃ L, V.Map L A X ∧ ∀ i, V.mem i A → ∀ j, V.mem j i → R (V.ev L j) (V.ev L i) := by
  have b : V.sub V.empty X := fun _ e => (V.laws.empty_spec _ e).elim
  obtain ⟨y,u,_⟩ := step V.empty b (sub_bound (fun _ e => (V.laws.empty_spec _ e).elim))
    (fun _ _ e => (V.laws.empty_spec _ e).elim)
  obtain ⟨f,m,w⟩ := totalize (R:=fun S z => ∀ x, V.mem x S → R x z)
    (DP.every ((DP.mem (DF.here _) (DF.here _).up.up).imp (h (DF.here _) (DF.here _).up)))
    (V.power X) X u
  obtain ⟨L,l,z⟩ := schedule a m
  refine ⟨L,l,?_⟩
  let pred := fun i => ∀ j, V.mem j i → R (V.ev L j) (V.ev L i)
  have d : DP (singleC V) pred :=
    DP.every ((DP.mem (DF.here _) (DF.input _).up).imp
      (h ((DF.const _ _).ev (DF.here _)) ((DF.const _ _).ev (DF.input _).up)))
  apply IU16410.Construct.induct pred d a.1
  intro i hi ih j hj
  have ii := a.1 _ hi
  obtain ⟨Y,e,k⟩ := image_sub (F:=V.ev L) (fun t => (DF.const _ _).ev t) i X
    (fun _ t => ev_mem l (ii _ t))
  have q : Y = past V X L i := by
    apply V.laws.ext
    intro x
    rw [e,past_iff]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨ev_mem l (ii _ hb),b,hb,by rw [ev_map l (ii _ hb)];exact (l.2 _ (ii _ hb)).2⟩
    rintro ⟨_,b,hb,t⟩
    exact ⟨b,hb,by rw [ev_map l (ii _ hb)];exact map_at l t⟩
  have sub : V.sub Y X := fun _ t => ((past_iff _ _ _ _ _).mp (q ▸ t)).1
  have lin : Ordered V R Y := by
    intro x y hx hy
    obtain ⟨i',ix,rfl⟩ := (e _).mp hx
    obtain ⟨j',jy,rfl⟩ := (e _).mp hy
    rcases (ord_mem a hi).2.2 _ _ ix jy with rfl|g|g
    · exact .inl rfl
    · exact .inr (.inl (ih _ jy _ g))
    exact .inr (.inr (ih _ ix _ g))
  rw [z i hi,←q]
  exact w Y ((V.laws.power_spec _ _).mpr sub)
    (step Y sub (IU16410.ZFCModel.trans k (IU16410.ZFCModel.trans (sub_bound ii) s)) lin)
    _ ((e _).mpr ⟨j,hj,rfl⟩)

end IU1636.Relative
