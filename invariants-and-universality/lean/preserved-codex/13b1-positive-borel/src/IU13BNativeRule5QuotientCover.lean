import IU13BNativeRule5QuotientTransfer

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- One unary partial map enumerates the entire target level at
arguments below α. It is the inverse of the gapless source labeling.
This includes Kuratowski pairs of arbitrary ordinals below α. -/
theorem unary_level_decoder {δ H X Y j τ α : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (k : Inaccessible V τ) (td : V.mem τ δ) (ad : V.mem α δ) (ha : Inaccessible V α)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (load : V.sub (V.app H α) Y) (jump : V.mem α (V.app j τ)) :
    ∃ D f, V.sub D τ ∧ V.Map f D (V.app H τ) ∧
      ∀ x, V.mem x (V.app H α) → ∃ a, V.mem a α ∧
        V.mem a (V.app j D) ∧ V.atPair (V.app j f) a x := by
  obtain ⟨W,w,wr⟩ := Unary.stored_hierarchy d h td
  obtain ⟨U,u⟩ := h.restrict d.1.1 ad
  obtain ⟨I,im,inj,labels⟩ := Labels.code_levels k w
  obtain ⟨D,f,ds,fm,rev⟩ := Labels.inverse_codes im inj
  have kr := h.ordinals d.1.1 (at_top _ _) _ td
  have kx := inc _ kr
  have wx := inc _ wr
  have sr : V.mem (V.app W τ) (V.app H δ) := by
    rw [← h.agree w d.1.1 (below_top td) (at_top _ _)]
    exact (h.2 _ (at_top _ _) _).mpr ⟨_,td,fun _ z => z⟩
  have sx := inc _ sr
  have dr := rank_subset_mem h kr ds
  have fx := inc _ (rank_map_mem d h dr sr fm)
  have ix := inc _ (rank_map_mem d h sr kr im)
  have ji := quotient_map_image e tx ty ix sx kx im
  have jf := quotient_map_image e tx ty fx (inc _ dr) sx fm
  have rel := Unary.transfer_levels e tx ty kx wx w k.1.1
  have jo := Labels.image_ordinal e ty kx k.1.1
  have inside : V.sub (V.succ α) (V.app j τ) := by
    intro i ia
    exact ((V.mem_succ _ _).mp ia).elim (jo.1 _ jump _) (fun eq => eq.symm ▸ jump)
  have read := Labels.transfer_labels w labels e tx ty kx wx ix
  have back := Labels.transfer_reverse rev e tx ty ix fx
  refine ⟨D,f,ds,by rw [h.agree w d.1.1 (below_top td) (at_top _ _)]; exact fm,?_⟩
  intro x xa
  obtain ⟨i,ia,xs⟩ := (h.2 _ (below_top ad) _).mp xa
  have si := inaccessible_succ_mem ha ia
  have isd := d.1.1.1 _ ad _ si
  have row := (rel.agree ty (e.1.2 _ wx).1 d.1.1 h ad inside load (below_top si)).mpr rfl
  have xi := (h.2 _ (below_top isd) x).mpr ⟨i,at_top _ _,xs⟩
  obtain ⟨a,ak,hit,prev⟩ := read _ (jo.1 _ jump _ si) _ row _ xi
  rw [h.agree u d.1.1 (below_top ad) (below_top si)] at prev
  have aa := Labels.label_small ha u si jo ak jump ji prev
  have ret := back _ _ (load _ xa) (ty _ (e.1.2 _ kx).1 _ ak) hit
  exact ⟨a,aa,(pair_domain jf ret).1,ret⟩

theorem QuotientValues.full_cover {δ H Ambient X Y j τ α E P Z c : V.obj}
    (qv : QuotientValues V Ambient τ α (V.app H (V.succ α)) E j P Z c)
    (d : Inaccessible V δ) (h : levels V δ H) (incl : V.sub (V.app H δ) Ambient)
    (k : Inaccessible V τ) (ta : V.mem τ α) (ad : V.mem α δ) (ha : Inaccessible V α)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (load : V.sub (V.app H α) Y) (jump : V.mem α (V.app j τ))
    (seed : ∀ D a, V.sub D τ → V.mem a α →
      (Scope.SeedMember V Ambient V.empty V.one E D a ↔ V.mem a (V.app j D))) :
    V.sub (V.app H α) Z := by
  have td := d.1.1.1 _ ad _ ta
  obtain ⟨D,f,ds,fm,decoder⟩ := unary_level_decoder d h k td ad ha e tx ty inc load jump
  have dr := rank_subset_mem h (h.ordinals d.1.1 (at_top _ _) _ td) ds
  have sr : V.mem (V.app H τ) (V.app H δ) :=
    (h.2 _ (at_top _ _) _).mpr ⟨_,td,fun _ z => z⟩
  have fr := rank_map_mem d h dr sr fm
  have sub := h.mono d.1.1 (below_top (inaccessible_succ_mem d ad)) (below_top ta)
  have fa : V.Map f D (V.app H (V.succ α)) :=
    ⟨fm.1,fun b bd => ⟨sub _ (fm.2 _ bd).1,(fm.2 _ bd).2⟩⟩
  intro x xa
  obtain ⟨a,aa,ak,hit⟩ := decoder _ xa
  have pp := (qv.stock (V.ordered f a)).mpr
    ⟨_,incl _ fr,_,aa,_,incl _ dr,ds,fa,(seed _ _ ds aa).mpr ak,rfl⟩
  have px := (qv.graph _ pp _).mpr ⟨_,_,_,rfl,(e.1.2 _ (inc _ fr)).2,hit⟩
  exact (pair_domain qv.map px).2

end IU13B1.RankClock.Rule5
