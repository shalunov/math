import IU4101LookupPoolAlignment

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101BottomBoard IU4101FirstSuccessorRestriction IU4101RawPayload IU4102.Native Classical
noncomputable section
namespace IU4101TwoSortPhysical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 18000000
set_option maxRecDepth 9500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem patch_successor_raw {a D F z s : M.obj}
    (raw : RawAddressData M.omega a D) (one : IU4102.succ z s)
    (bits : IU4102.graph F (IU4102.el M.omega) (fun S => IU4102.sub S M.omega)) :
    RawAddressData M.omega a (patch a s D F) := by
  have pr := patch_graph a s D F
  have other {i x : M.obj} (v : IU4102.val (patch a s D F) i x) (ne : i ≠ s) :
      IU4102.val D i x := by
    obtain ⟨ia,e⟩ := (pr.2 _ _).mp v
    have xe : x = read M D i := by simpa [patchVal,ne] using e
    exact xe.symm ▸ legal_read_old raw.family ia
  refine ⟨pr.1,?_,?_,?_⟩
  · intro i f v nv
    have ne : i ≠ s := fun e => (e ▸ nv) z ((one z).mpr (.inr rfl))
    exact raw.base _ _ (other v ne) nv
  · intro i j f v cs
    by_cases e : i = s
    · subst i
      have eq : f = F := by simpa [patchVal] using ((pr.2 _ _).mp v).2
      exact eq.symm ▸ bits
    · exact raw.successor _ _ _ (other v e) cs
  · intro i f v lim
    have ne : i ≠ s := fun e => (e ▸ lim).2 ⟨z,one⟩
    exact raw.limit _ _ (other v ne) lim

theorem edge_index_code {z i D : Γ → M.obj} {rank loRec upRec : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D)
    (dr : Num A rank) (da : Num A loRec) (db : Num A upRec) :
    Num A (fun t => edgeIndex (z t) (i t) (D t) (rank t) (loRec t) (upRec t)) :=
  field_word_code dr da.lo da.hi.lo db.lo (restrict_record_code dz di dd da.hi db).hi

def Edge (z i D : M.obj) (rank : N M) (table : Real M) (upper lower : N M) :=
  bit table (edgeIndex z i D rank lower upper) = 1

theorem edge_code {z i D : Γ → M.obj} {rank upper lower : Γ → N M} {t : Γ → Real M}
    (dz : V A z) (di : V A i) (dd : V A D) (dr : Num A rank)
    (dt : RV A t) (du : Num A upper) (dl : Num A lower) :
    IU823FO.D A (fun a => Edge (z a) (i a) (D a) (rank a) (t a) (upper a) (lower a)) :=
  (dt.bit.call (edge_index_code dz di dd dr dl du)).eq (Num.const 1)

def maskOf (z i D : M.obj) (rank : N M) (table : Real M) (lower : Fn M) (up : N M) :=
  IU311Internal.cut M M.omega (fun j => Edge z i D rank table up (lower (asN M j)))

theorem mask_def {z i D : Γ → M.obj} {rank up : Γ → N M} {table : Γ → Real M} {lower : Γ → Fn M}
    (dz : V A z) (di : V A i) (dd : V A D) (dr : Num A rank) (dt : RV A table)
    (da : FnV A lower) (du : Num A up) :
    V A (fun x => maskOf (z x) (i x) (D x) (rank x) (table x) (lower x) (up x)) :=
  IU311Internal.vCut (V.const _) (edge_code dz.up di.up dd.up dr.up dt.up du.up
    (da.up.call (Num.norm (V.last A))))

theorem mask_reads (z i D : M.obj) (rank : N M) (table : Real M) {lower : Fn M}
    (hl : Inside lower) (up j : N M) :
    M.mem j.v (maskOf z i D rank table lower up) ↔ Edge z i D rank table up (lower j) := by
  unfold maskOf
  rw [IU311Internal.mem_cut _ (edge_code (V.const z) (V.const i) (V.const D) (Num.const rank)
    (RV.const table) (Num.const up) ((FnV.fixed hl).call (Num.norm (V.root M)))),
    and_iff_right j.ok,asN_v]

theorem mask_sub (z i D : M.obj) (rank : N M) (table : Real M) {lower : Fn M}
    (hl : Inside lower) (up : N M) :
    IU4102.sub (maskOf z i D rank table lower up) M.omega := by
  unfold maskOf
  intro j h
  exact ((IU311Internal.mem_cut _ (edge_code (V.const z) (V.const i) (V.const D) (Num.const rank)
    (RV.const table) (Num.const up) ((FnV.fixed hl).call (Num.norm (V.root M)))) j).mp h).1

def maskBank (z i D : M.obj) (rank : N M) (table : Real M) (lower upper : Fn M) :=
  graphSet M.omega (fun j => maskOf z i D rank table lower (upper (asN M j)))

theorem mask_bank_good (z i D : M.obj) (rank : N M) (table : Real M) {lower upper : Fn M}
    (lo : Inside lower) (up : Inside upper) :
    IU4102.graph (maskBank z i D rank table lower upper)
      (IU4102.el M.omega) (fun S => IU4102.sub S M.omega) ∧
    ∀ j k : N M,
      M.mem k.v (read M (maskBank z i D rank table lower upper) j.v) ↔
        Edge z i D rank table (upper j) (lower k) := by
  obtain ⟨g,eg⟩  := built_graph M.omega (P:=fun S => IU4102.sub S M.omega)
    (mask_def (V.const z) (V.const i) (V.const D) (Num.const rank) (RV.const table)
      (FnV.fixed lo) ((FnV.fixed up).call (Num.norm (V.root M))))
    (fun a _ => mask_sub z i D rank table lo (upper (asN M a)))
  refine ⟨g,fun j k => ?_⟩
  have v := (eg _ _).mpr ⟨j.ok,by rw [asN_v]⟩
  unfold maskBank
  rw [read_old g v]
  exact mask_reads z i D rank table lo _ _


def bottomArray (p z D : M.obj) (lower : Fn M) :=
  IU311Internal.tab M M.omega (fun j => IU4101BottomRecords.outputAt p z D (lower (pred (asN M j))))

theorem bottom_array_code {p z D : Γ → M.obj} {lower : Γ → Fn M}
    (dp : V A p) (dz : V A z) (dd : V A D) (lo : FnV A lower) :
    V A (fun x => bottomArray (p x) (z x) (D x) (lower x)) :=
  IU311Internal.vTab (V.const _) (IU4101BottomRecords.output_at_code dp.up dz.up dd.up
    (lo.up.call (Num.norm (V.last A)).pred))

theorem bottom_array_reads (p z D : M.obj) {lower : Fn M} (lo : Inside lower) (j : N M) :
    read M (bottomArray p z D lower) (S j).v = IU4101BottomRecords.outputAt p z D (lower j) := by
  have e := IU311Internal.tab_spec M.omega (IU4101BottomRecords.output_at_code (V.const p) (V.const z)
    (V.const D) ((FnV.fixed lo).call (Num.norm (V.root M)).pred))
  have rd := e.2 _ (S j).ok
  rwa [asN_v,pred_s] at rd

def render (a z s p x base : M.obj) (rank : N M) (table : Real M) (lower upper : Fn M) :=
  patch a s (patch a z base (bottomRoster (bottomArray p z x lower)))
    (maskBank z s x rank table lower upper)

theorem render_code {a z s p x base : Γ → M.obj} {rank : Γ → N M} {table : Γ → Real M}
    {lower upper : Γ → Fn M} (da : V A a) (dz : V A z) (ds : V A s)
    (dp : V A p) (dx : V A x) (db : V A base) (dr : Num A rank) (dt : RV A table)
    (dl : FnV A lower) (du : FnV A upper) :
    V A (fun t => render (a t) (z t) (s t) (p t) (x t) (base t)
      (rank t) (table t) (lower t) (upper t)) := by
  unfold render maskBank
  exact patch_fo da ds (patch_fo da dz db (bottom_roster_code (bottom_array_code dp dz dx dl)))
    (graphSet_code (V.const _) (mask_def dz.up ds.up dx.up dr.up dt.up dl.up
      (du.up.call (Num.norm (V.last A)))))

theorem render_actual {P : RawPlan M} {z s p K x base : M.obj} (rank : N M) (table : Real M)
    {lower upper : Fn M} (lo : Inside lower) (up : Inside upper)
    (raw : IU311Internal.Raw M p K)
    (za : M.mem z P.a) (sa : M.mem s P.a) (zv : IU4102.void z) (one : IU4102.succ z s)
    (baseX : M.mem base P.X) :
    let y := render P.a z s p x base rank table lower upper
    M.mem y P.X ∧
    (∀ j : N M, (IU4101ProductRows.zeroEncode (read M (read M y z) j.v)).v =
      IU4101BottomRecords.outputAt p z x (lower j)) ∧
    (∀ j k : N M, RawTest y s j.v k.v (0 : N M).v ↔ Edge z s x rank table (upper j) (lower k)) ∧
    ∀ i, M.mem i P.a → i ≠ z → i ≠ s → read M y i = read M base i := by
  let a := bottomArray p z x lower
  let F := bottomRoster a
  let B := maskBank z s x rank table lower upper
  let d := patch P.a z base F
  let y := patch P.a s d B
  have bd := bottom_roster_actual a
  have mb := mask_bank_good z s x rank table lo up
  have dy := patch_raw P.H zv ((P.raw _).mp baseX) bd.1
  have ry := patch_successor_raw dy one mb.1
  have diff : z ≠ s := fun e => zv z ((e.symm ▸ one z).mpr (.inr rfl))
  have iz : read M y z = F := (patch_read_other za diff).trans (patch_read_same za)
  have iS : read M y s = B := patch_read_same sa
  refine ⟨(P.raw _).mpr ry,fun j => ?_,fun j k => ?_,fun i ia inu ins => ?_⟩
  · change (IU4101ProductRows.zeroEncode (read M (read M y z) j.v)).v = _
    rw [iz,read_old bd.1 (bd.2 j)]
    unfold bottomDatum
    rw [IU4101ZeroPrefix.encode_bottom_datum,bottom_array_reads p z x lo j]
    obtain ⟨v,h⟩ := (IU311Internal.real_iff _ _).mp
      (IU4101BottomWords.payload_real raw _ _ _)
    simp only [IU4101BottomRecords.outputAt] at *
    rw [h,view_eq]
  · change RawTest y s j.v k.v (0 : N M).v ↔ _
    have v : IU4102.val y s B := iS ▸ legal_read_old ry.family sa
    have v' := legal_read_old mb.1 j.ok
    exact (rawTestBit ry v v' one).trans (mb.2 _ _)
  · exact (patch_read_other ia ins).trans (patch_read_other ia inu)

end IU4101TwoSortPhysical
