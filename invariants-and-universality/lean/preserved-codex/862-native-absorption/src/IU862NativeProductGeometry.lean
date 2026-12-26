import IU862NativePositiveSections

/-! The literal model-coded Cantor pairing between tapes and countable
rows, together with the factorization of each finite tape cylinder
into finitely many actual row tests. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

theorem cp_surj_internal (k : N M) : ∃ i j, cp i j = k := by
  apply D.ind (r:=fun k => ∃ i j, cp i j = k) _
    ⟨0,0,by simp [cp]⟩ _ k
  · fd
  · rintro n ⟨i,j,rfl⟩
    rcases casesN i with rfl|⟨i,rfl⟩
    · refine ⟨S j,0,?_⟩
      simp [cp,ts,ps]
    · refine ⟨i,S j,?_⟩
      simp [cp,sp,ps]

theorem cp_undo_internal (k : N M) : cp (lo k) (hi k) = k := by
  obtain ⟨i,j,rfl⟩ := cp_surj_internal k
  simp

theorem cp_col_strict (i : N M) {j k : N M} (h : j < k) :
    cp i j < cp i k := by
  unfold cp
  apply llt (monoL _ (monoT (monoR _ (.inr h)))) (strictR _ h)

theorem cp_row_strict (j : N M) {i k : N M} (h : i < k) :
    cp i j < cp k j := by
  apply cp_lt
  simpa [comm i j,comm k j] using strictR j h

def FlatBits (M : Model.{u}) (r : M.obj) (k : N M) : N M :=
  bit (view M (read M r (lo k).v)) (hi k)

def Flatten (M : Model.{u}) (r : M.obj) : Real M := tape (FlatBits M r)

theorem fnFlatBits {Γ : Type u} {A : Ctx M Γ} {r : Γ → M.obj} (dr : V A r) :
    FnV A (fun t => FlatBits M (r t)) := by
  unfold FnV
  let k := Num.norm (V.last A)
  exact (RV.view (dr.up.rd k.lo.v)).bit.call k.hi

theorem vFlatten {Γ : Type u} {A : Ctx M Γ} {r : Γ → M.obj} (dr : V A r) :
    RV A (fun t => Flatten M (r t)) := (fnFlatBits dr).tape

theorem flatten_bit (r : M.obj) (k : N M) :
    bit (Flatten M r) k = FlatBits M r k := by
  unfold Flatten
  rw [((fnFlatBits (V.const (A:=base M) r)).internal M.empty).bit_tape]
  exact bit_bool _ _

def Unflatten (M : Model.{u}) (x : Real M) :=
  InternalGraph M M.omega (fun i => (IU881.row M x (asN M i)).v)

theorem unflatten_graph (x : Real M) :
    GraphOn M M.omega (Unflatten M x) (fun i => (IU881.row M x (asN M i)).v) :=
  internal_graph_spec (IU881.rowV (RV.const x) (Num.norm (V.root M))).v

theorem unflatten_raw (x : Real M) : M.mem (Unflatten M x) (RawSpace M M.omega) :=
  (rawSpace_spec _ _).mpr (maps_of_graph (unflatten_graph x) (fun _ _ =>
    (C_spec _).mpr ⟨_,rfl⟩))

theorem vUnflatten {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} (dx : RV A x) :
    V A (fun t => Unflatten M (x t)) := by
  apply V.spec (r:=fun t G => GraphOn M M.omega G
    (fun i => (IU881.row M (x t) (asN M i)).v))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    let i := V.last A.up.up
    exact (i.mem (V.const _)).and ((V.last A.up).up.eq
      (i.ord (IU881.rowV dx.up.up.up (Num.norm i)).v))
  · exact fun t G => ⟨fun h => M.ext _ _ fun z => (h z).trans (unflatten_graph _ z).symm,
      by rintro rfl; exact unflatten_graph _⟩

theorem unflatten_bit (x : Real M) (i j : N M) :
    bit (view M (read M (Unflatten M x) i.v)) j = bit x (cp i j) := by
  rw [at_read (unflatten_graph x) i.ok,asN_v,view_eq]
  unfold bit
  by_cases h : M.mem (cp i j).v x.v
  · rw [ite_eq_left ((IU881.row_spec x i j).mpr h),ite_eq_left h]
  · rw [ite_eq_right (fun a => h ((IU881.row_spec x i j).mp a)),ite_eq_right h]

theorem flatten_unflatten (x : Real M) : Flatten M (Unflatten M x) = x := by
  apply Real.by_bit
  intro k
  rw [flatten_bit,FlatBits,unflatten_bit,cp_undo_internal]

theorem view_cancel_of_real {x : M.obj} (hx : M.mem x (C M)) : (view M x).v = x := by
  obtain ⟨r,rfl⟩ := (C_spec _).mp hx
  rw [view_eq]

theorem unflatten_flatten {r : M.obj} (hr : M.mem r (RawSpace M M.omega)) :
    Unflatten M (Flatten M r) = r := by
  have rg := ((rawSpace_spec _ _).mp hr)
  apply M.ext
  intro z
  rw [unflatten_graph,rg.1]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  let ii : N M := ⟨i,hi⟩
  have ev : IU881.row M (Flatten M r) ii = view M (read M r ii.v) := by
    apply Real.by_bit
    intro j
    have q := unflatten_bit (Flatten M r) ii j
    rw [at_read (unflatten_graph (Flatten M r)) ii.ok,asN_v,view_eq,flatten_bit,FlatBits,lo_cp,hi_cp] at q
    exact q
  change (_ = M.ordered ii.v (IU881.row M (Flatten M r) (asN M ii.v)).v) ↔
    (_ = M.ordered ii.v (read M r ii.v))
  rw [asN_v,ev,view_cancel_of_real (rg.2 ii.v ii.ok)]

def TapePrefix (M : Model.{u}) (n : N M) (x y : Real M) :=
  ∀ k : N M, k < n → bit x k = bit y k

def RowMatch (M : Model.{u}) (n i : N M) (x y : Real M) :=
  ∀ j : N M, cp i j < n → bit x (cp i j) = bit y j

def RowEvent (M : Model.{u}) (n i : N M) (x : Real M) :=
  collect M fun y => M.mem y (C M) ∧ RowMatch M n i x (view M y)

variable {Γ : Type u} {A : Ctx M Γ}

theorem dRowMatch {n i : Γ → N M} {x y : Γ → Real M}
    (dn : Num A n) (di : Num A i) (dx : RV A x) (dy : RV A y) :
    D A (fun t => RowMatch M (n t) (i t) (x t) (y t)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  let q := di.up.cp j
  exact (q.lt dn.up).imp ((dx.up.bit.call q).eq (dy.up.bit.call j))

theorem rowEvent_spec (n i : N M) (x : Real M) (y : M.obj) :
    M.mem y (RowEvent M n i x) ↔ M.mem y (C M) ∧ RowMatch M n i x (view M y) :=
  collect_spec _ (sep _ (dRowMatch (Num.const n) (Num.const i) (RV.const x)
    (RV.view (V.root M)))) _

theorem vRowEvent {n i : Γ → N M} {x : Γ → Real M}
    (dn : Num A n) (di : Num A i) (dx : RV A x) :
    V A (fun t => RowEvent M (n t) (i t) (x t)) := by
  apply V.spec (r:=fun t E => ∀ y, M.mem y E ↔ M.mem y (C M) ∧
    RowMatch M (n t) (i t) (x t) (view M y))
  · apply D.all
    let y := V.last A.up
    exact (y.mem (V.last A).up).iff ((y.mem (V.const _)).and
      (dRowMatch dn.up.up di.up.up dx.up.up (RV.view y)))
  · exact fun t E => ⟨fun h => M.ext _ _ fun z => (h z).trans (rowEvent_spec _ _ _ z).symm,
      by rintro rfl; exact rowEvent_spec _ _ _⟩

theorem rowEvent_full {n i : N M} (h : n ≤ i) (x : Real M) : RowEvent M n i x = C M := by
  apply M.ext
  intro y
  rw [rowEvent_spec,and_iff_left_iff_imp]
  exact fun _ j c => (nlt (ll h (cpL i j)) c).elim

theorem tapePrefix_iff_rectangle {r : M.obj} (hr : M.mem r (RawSpace M M.omega))
    (n : N M) (x : Real M) :
    TapePrefix M n x (Flatten M r) ↔
      ∀ i : N M, i < n → M.mem (read M r i.v) (RowEvent M n i x) := by
  constructor
  · intro h i _
    apply (rowEvent_spec _ _ _ _).mpr
    refine ⟨((rawSpace_spec _ _).mp hr).2 _ i.ok,?_⟩
    intro j e
    simpa [flatten_bit,FlatBits] using h (cp i j) e
  · intro h k e
    have lower : lo k ≤ k := by
      simpa only [cp_undo_internal] using cpL (lo k) (hi k)
    have l := llt lower e
    have q := (rowEvent_spec _ _ _ _).mp (h (lo k) l)
    rw [flatten_bit,FlatBits]
    simpa only [cp_undo_internal] using q.2 (hi k) (by simpa only [cp_undo_internal] using e)

theorem tapePrefix_same_rows {n i : N M} {x y : Real M}
    (h : TapePrefix M n x y) : RowEvent M n i x = RowEvent M n i y := by
  apply M.ext
  intro r
  rw [rowEvent_spec,rowEvent_spec]
  exact and_congr_right fun _ => ⟨fun hx j e => (h _ e).symm.trans (hx _ e),
    fun hy j e => (h _ e).trans (hy _ e)⟩

theorem grid_has_tape_bound (k : N M) :
    ∃ n : N M, ∀ i j : N M, i < k → j < k → cp i j < n :=
  ⟨S (cp k k),fun _ _ h g =>
    trans (IU823FO.trans (cp_row_strict _ h) (cp_col_strict _ g)) (next _)⟩

theorem tape_prefix_controls_grid {r s : M.obj} {k : N M} :
    TapePrefix M (S (cp k k)) (Flatten M r) (Flatten M s) → GridAgree M k r s := by
  intro a i j h g
  have c := a (cp i j) (trans (IU823FO.trans (cp_row_strict _ h) (cp_col_strict _ g)) (next _))
  simpa [flatten_bit,FlatBits] using c

theorem grid_controls_tape_prefix {r s : M.obj} {n : N M} (h : GridAgree M n r s) :
    TapePrefix M n (Flatten M r) (Flatten M s) := by
  intro k d
  have e : cp (lo k) (hi k) < n := by rwa [cp_undo_internal]
  simpa [flatten_bit,FlatBits] using h (lo k) (hi k)
    (llt (cpL _ _) e) (llt (cpR _ _) e)

end IU862.Native.Iteration.Raw
end
