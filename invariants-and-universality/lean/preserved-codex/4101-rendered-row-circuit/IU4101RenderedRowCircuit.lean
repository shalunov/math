import IU4101RenderedObservation
import IU4101RawPrefixCircuit

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawNameCircuit IU4101BottomRecords IU4101CircuitExtension
open IU4101FirstSuccessorRestriction IU4101LookupPoolAlignment IU4101TwoSortRun
open IU4101RenderedObservation Classical
open IU4101DenseMixed (pair_split)
open IU4101SuccessorCircuit (t2 t3)
noncomputable section
namespace IU4101RenderedRowCircuit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 22000000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def bottomGate (v k n b : N M) :=
  IU4101CircuitUnion.gate 0 (cp (look (stageL v) k) (cp n b))
def topGate (v k n : N M) :=
  IU4101CircuitUnion.gate 1 (IU4101EdgeCircuit.edgeGate (look (stageL v) n) (look (stageU v) k))

def negGate (v i : N M) := cp 1 (cp v i)
def posGate (v i : N M) := cp (t2 M) (cp v i)
def wordGate (v w : N M) := cp (t3 M) (cp v w)

def BadGate (v k : N M) := if hi (pred k) = 0 then negGate v (lo (pred k))
  else posGate v (lo (pred k))

def Input (e : Params M) (g w : N M) :=
  lo g = 1 ∧ Other e (lo (hi g)) (hi (hi g)) ∧ w = topWord M

def Next (e : Params M) (g d : N M) :=
  let v := lo (hi g)
  let i := hi (hi g)
  (lo g = 1 ∧ ((∃ k n b : N M, Low e i k n b ∧ d = old (bottomGate v k n b)) ∨
    ∃ k n : N M, High e i k n ∧ d = old (topGate v k n))) ∨
  (lo g = t2 M ∧ d = negGate v i) ∨
  (lo g = t3 M ∧ ∃ j : N M, j < lo i ∧ look i j ≠ 0 ∧ d = BadGate v (look i j))

def PositiveRead (e : Params M) (t : M.obj) (v i : N M) :=
  Other e v i ∨ (∃ k n b : N M, Low e i k n b ∧ M.mem (bottomGate v k n b).v t) ∨
    ∃ k n : N M, High e i k n ∧ M.mem (topGate v k n).v t

def WordRead (e : Params M) (t : M.obj) (v w : N M) :=
  ∀ j : N M, j < lo w → look w j ≠ 0 →
    let k := pred (look w j)
    if hi k = 0 then PositiveRead e t v (lo k) else ¬ PositiveRead e t v (lo k)

def New (e : Params M) (t : M.obj) (g : N M) :=
  let v := lo (hi g)
  let i := hi (hi g)
  (lo g = 1 → ¬ PositiveRead e t v i) ∧
    (lo g = t2 M → PositiveRead e t v i) ∧ (lo g = t3 M → WordRead e t v i)

private theorem bcode {v k n b : Γ → N M} (dv : Num A v) (dk : Num A k) (dn : Num A n)
    (db : Num A b) : Num A (fun x => bottomGate (v x) (k x) (n x) (b x)) :=
  (Num.const 0).cp ((dv.lo.look dk).cp (dn.cp db))

private theorem tcode {v k n : Γ → N M} (dv : Num A v) (dk : Num A k) (dn : Num A n) :
    Num A (fun x => topGate (v x) (k x) (n x)) :=
  (Num.const 1).cp ((Num.const _).cp ((dv.lo.look dn).cp (dv.hi.lo.look dk)))

private theorem badcode {v k : Γ → N M} (dv : Num A v) (dk : Num A k) :
    Num A (fun x => BadGate (v x) (k x)) :=
  Num.cond (dk.pred.hi.eq (Num.const 0)) ((Num.const 1).cp (dv.cp dk.pred.lo))
    ((Num.const _).cp (dv.cp dk.pred.lo))

theorem next_code (e : Params M) : NumRel (Next e) := by
  intro Γ A g d dg dd
  let v := dg.hi.lo
  let i := dg.hi.hi
  have low : IU823FO.D A (fun x => ∃ k n b : N M,
      Low e (hi (hi (g x))) k n b ∧ d x = old (bottomGate (lo (hi (g x))) k n b)) := by
    apply IU823FO.D.exN
    apply IU823FO.D.exN
    apply IU823FO.D.exN
    let k := (Num.norm (V.last A)).up.up
    let n := (Num.norm (V.last A.up)).up
    let b := Num.norm (V.last A.up.up)
    exact (low_code e i.up.up.up k n b).and
      (dd.up.up.up.eq ((Num.const 0).cp (bcode v.up.up.up k n b)))
  have high : IU823FO.D A (fun x => ∃ k n : N M,
      High e (hi (hi (g x))) k n ∧ d x = old (topGate (lo (hi (g x))) k n)) := by
    apply IU823FO.D.exN
    apply IU823FO.D.exN
    let k := (Num.norm (V.last A)).up
    let n := Num.norm (V.last A.up)
    exact (high_code e i.up.up k n).and (dd.up.up.eq ((Num.const 0).cp (tcode v.up.up k n)))
  refine ((dg.lo.eq (Num.const 1)).and (low.or high)).or
    (((dg.lo.eq (Num.const (t2 M))).and (dd.eq ((Num.const 1).cp (v.cp i)))).or
      ((dg.lo.eq (Num.const (t3 M))).and ?_))
  apply IU823FO.D.exN
  let j := Num.norm (V.last A)
  exact (j.lt i.up.lo).and (((i.up.look j).eq (Num.const 0)).neg.and
    (dd.up.eq (badcode v.up (i.up.look j))))

theorem input_code (e : Params M) : NumRel (Input e) := by
  intro Γ A g w dg dw
  exact (dg.lo.eq (Num.const 1)).and ((other_code e dg.hi.lo dg.hi.hi).and (dw.eq (Num.const (topWord M))))

private theorem pos_code (e : Params M) {t : Γ → M.obj} (dt : V A t) {v i : Γ → N M}
    (dv : Num A v) (di : Num A i) :
    IU823FO.D A (fun x => PositiveRead e (t x) (v x) (i x)) := by
  refine (other_code e dv di).or ?_
  apply IU823FO.D.or
  · apply IU823FO.D.exN
    apply IU823FO.D.exN
    apply IU823FO.D.exN
    let k := (Num.norm (V.last A)).up.up
    let n := (Num.norm (V.last A.up)).up
    let b := Num.norm (V.last A.up.up)
    exact (low_code e di.up.up.up k n b).and ((bcode dv.up.up.up k n b).v.mem dt.up.up.up)
  · apply IU823FO.D.exN
    apply IU823FO.D.exN
    let k := (Num.norm (V.last A)).up
    let n := Num.norm (V.last A.up)
    exact (high_code e di.up.up k n).and ((tcode dv.up.up k n).v.mem dt.up.up)

private theorem word_code (e : Params M) {t : Γ → M.obj} (dt : V A t) {v w : Γ → N M}
    (dv : Num A v) (dw : Num A w) :
    IU823FO.D A (fun x => WordRead e (t x) (v x) (w x)) := by
  apply IU823FO.D.allN
  let j := Num.norm (V.last A)
  let k := dw.up.look j
  let d := k.pred
  let pc := pos_code e dt.up dv.up d.lo
  refine (j.lt dw.up.lo).imp (((k.eq (Num.const 0)).neg).imp ?_)
  exact (((d.hi.eq (Num.const 0)).imp pc).and
    ((d.hi.eq (Num.const 0)).neg.imp pc.neg)).congr (fun a => by
    dsimp only
    by_cases h : hi (pred (look (w a.1) (asN M a.2))) = 0 <;> simp [h])

theorem new_code (e : Params M) : TruthRel (New e) := by
  intro Γ A t g dt dg
  let p := pos_code e dt dg.hi.lo dg.hi.hi
  exact ((dg.lo.eq (Num.const 1)).imp p.neg).and
    (((dg.lo.eq (Num.const (t2 M))).imp p).and
      ((dg.lo.eq (Num.const (t3 M))).imp (word_code e dt dg.hi.lo dg.hi.hi)))

private theorem one2 (M : Model.{u}) : (1 : N M) ≠ t2 M := by
  intro h
  exact (nz (M:=M)) (injS (show S (0 : N M) = S 1 from h)).symm

private theorem two3 (M : Model.{u}) : t2 M ≠ t3 M := by
  intro h
  exact one2 M (injS h)

private theorem one3 (M : Model.{u}) : (1 : N M) ≠ t3 M := by
  intro h
  exact (sn (1 : N M)) (injS h).symm

theorem next_down (e : Params M) (g d : N M) (h : Next e g d) : lo d < lo g := by
  rcases h with ⟨hg,low|high⟩|⟨hg,rfl⟩|⟨hg,j,_,_,rfl⟩
  · obtain ⟨k,n,b,_,rfl⟩ := low
    simpa only [hg,old,lo_cp] using (show (0 : N M) < 1 from next 0)
  · obtain ⟨k,n,_,rfl⟩ := high
    simpa only [hg,old,lo_cp] using (show (0 : N M) < 1 from next 0)
  · simpa only [hg,negGate,lo_cp] using (show (1 : N M) < t2 M from next 1)
  · unfold BadGate
    split
    · simpa only [hg,negGate,lo_cp] using (show (1 : N M) < t3 M from IU823FO.trans (next (1 : N M)) (next (t2 M)))
    · simpa only [hg,posGate,lo_cp] using (show t2 M < t3 M from next (t2 M))

private theorem neg_read (e : Params M) (t : M.obj) (v i : N M) :
    New e t (negGate v i) ↔ ¬ PositiveRead e t v i := by
  simp [New,negGate,one2 M,one3 M]

private theorem pos_read (e : Params M) (t : M.obj) (v i : N M) :
    New e t (posGate v i) ↔ PositiveRead e t v i := by
  simp [New,posGate,(one2 M).symm,two3 M]

private theorem word_read (e : Params M) (t : M.obj) (v w : N M) :
    New e t (wordGate v w) ↔ WordRead e t v w := by
  simp [New,wordGate,(one3 M).symm,(two3 M).symm]

private theorem no_edge_input {e : Params M} (L R x : M.obj) (g : N M)
    (g0 : lo g ≠ 0) (g1 : lo g ≠ 1) : ¬ TestHit L R x (Input e) g := by
  rintro ⟨j,h,r⟩
  exact h.elim (fun a => g0 a.1) (fun a => g1 a.2.1)

private theorem bad_read (e : Params M) (t : M.obj) (v k : N M) :
    Truth (New e) t (BadGate v k) ↔
    ¬ (if hi (pred k) = 0 then PositiveRead e t v (lo (pred k)) else
      ¬ PositiveRead e t v (lo (pred k))) := by
  unfold BadGate
  split
  · exact (active_read _ _ (by simp [negGate,nz])).trans (neg_read _ _ _ _)
  · exact (active_read _ _ (by simp [posGate,t2,sn])).trans ((pos_read _ _ _ _).trans not_not.symm)

theorem semantics (e : Params M) {C x : M.obj} (basis : Refined e.P C e.B) (hx : M.mem x e.P.X)
    (E L t : M.obj) (g : N M) (g0 : lo g ≠ 0) :
    New e t g ↔ ¬ TestHit L e.B x (Input e) g ∧ ¬ EdgeHit E t (Next e) (New e) g := by
  let v := lo (hi g)
  let i := hi (hi g)
  have eq : cp (lo g) (cp v i) = g := by rw [show cp v i = hi g from pair_split (hi g),pair_split]
  by_cases g1 : lo g = 1
  · have ge : negGate v i = g := by unfold negGate; rwa [←g1]
    rw [←ge,neg_read]
    have inp : TestHit L e.B x (Input e) (negGate v i) ↔ Other e v i := by
      have r (j : N M) : Inputs L (Input e) (negGate v i) j ↔
          Other e v i ∧ j = topWord M := by simp [Inputs,Input,negGate,nz]
      exact ⟨fun ⟨j,h,_⟩ => ((r j).mp h).1,
        fun h => ⟨_,(r _).mpr ⟨h,rfl⟩,(top_word_rows e.P basis x).mpr hx⟩⟩
    have edge : EdgeHit E t (Next e) (New e) (negGate v i) ↔
        (∃ k n b : N M, Low e i k n b ∧ M.mem (bottomGate v k n b).v t) ∨
          (∃ k n : N M, High e i k n ∧ M.mem (topGate v k n).v t) := by
      have r (d : N M) : Edges E (Next e) (negGate v i) d ↔
          (∃ k n b : N M, Low e i k n b ∧ d = old (bottomGate v k n b)) ∨
            ∃ k n : N M, High e i k n ∧ d = old (topGate v k n) := by
        simp [Edges,Next,negGate,nz,one2 M,one3 M]
      constructor
      · rintro ⟨d,h,ht⟩
        rcases (r d).mp h with ⟨k,n,b,lo',rfl⟩|⟨k,n,hi',rfl⟩
        · exact .inl ⟨k,n,b,lo',(old_read _ _ _).mp ht⟩
        · exact .inr ⟨k,n,hi',(old_read _ _ _).mp ht⟩
      · rintro (⟨k,n,b,lo',ht⟩|⟨k,n,hi',ht⟩)
        · exact ⟨_,(r _).mpr (.inl ⟨k,n,b,lo',rfl⟩),(old_read _ _ _).mpr ht⟩
        · exact ⟨_,(r _).mpr (.inr ⟨k,n,hi',rfl⟩),(old_read _ _ _).mpr ht⟩
    rw [inp,edge]
    exact not_or
  by_cases g2 : lo g = t2 M
  · have ge : posGate v i = g := by unfold posGate; rwa [←g2]
    rw [←ge,pos_read]
    have h := no_edge_input (e:=e) L e.B x (posGate v i) (by simp [posGate,t2,sn])
      (by simp [posGate,(one2 M).symm])
    rw [and_iff_right h]
    have edge : EdgeHit E t (Next e) (New e) (posGate v i) ↔ ¬ PositiveRead e t v i := by
      have r (d : N M) : Edges E (Next e) (posGate v i) d ↔ d = negGate v i := by
        simp [Edges,Next,posGate,show t2 M ≠ 0 from sn _,(one2 M).symm,two3 M]
      have n : Truth (New e) t (negGate v i) ↔ ¬ PositiveRead e t v i :=
        (active_read _ _ (by simp [negGate,nz])).trans (neg_read _ _ _ _)
      exact ⟨fun ⟨d,h,a⟩ => n.mp (((r d).mp h) ▸ a),
        fun a => ⟨_,(r _).mpr rfl,n.mpr a⟩⟩
    exact (not_congr edge).trans not_not |>.symm
  by_cases g3 : lo g = t3 M
  · have ge : wordGate v i = g := by unfold wordGate; rwa [←g3]
    rw [←ge,word_read]
    have h := no_edge_input (e:=e) L e.B x (wordGate v i) (by simp [wordGate,t3,sn])
      (by simp [wordGate,(one3 M).symm])
    rw [and_iff_right h]
    have r (d : N M) : Edges E (Next e) (wordGate v i) d ↔
        ∃ j : N M, j < lo i ∧ look i j ≠ 0 ∧ d = BadGate v (look i j) := by
      simp [Edges,Next,wordGate,show t3 M ≠ 0 from sn _,(one3 M).symm,(two3 M).symm]
    constructor
    · intro all ex
      obtain ⟨d,edge,ht⟩ := ex
      obtain ⟨j,lt,ne,rfl⟩ := (r d).mp edge
      exact ((bad_read e t v _).mp ht) (all j lt ne)
    · intro fail j lt ne
      exact Classical.byContradiction fun no => fail ⟨_,(r _).mpr ⟨j,lt,ne,rfl⟩,
        (bad_read e t v _).mpr no⟩
  have h := no_edge_input (e:=e) L e.B x g g0 g1
  rw [and_iff_right h]
  have no : ¬ EdgeHit E t (Next e) (New e) g := by
    rintro ⟨d,h,_⟩
    simp [Edges,Next,g0,g1,g2,g3] at h
  exact iff_of_true (by simp [New,g1,g2,g3]) no

theorem actual_rendered_row_circuit (e : Params M) {C K : M.obj}
    (basis : Refined e.P C e.B) (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a) (zv : IU4102.void e.z)
    (one : IU4102.succ e.z e.s) :
    ∃ E L, IU4101.Matrix M.omega E ∧ IU4101.Matrix M.omega L ∧ IU4101.Founded M.omega E ∧
      ∀ x, M.mem x e.P.X → ∃ t, IU4101.Eval M.omega e.B E L x t ∧
        ∀ v w : N M, M.mem (wordGate v w).v t ↔
          IU4102.row e.B w.v (image {e with x := x} v) := by
  obtain ⟨L₀,m₀,f₀,g₀⟩ := IU4101RawPrefixCircuit.actual_bottom_payload_bit_circuit e.P basis za zv (aligned_raw raw).1
  obtain ⟨E₁,L₁,m₁,n₁,f₁,g₁⟩ := IU4101EdgeCircuit.actual_edge_bit_circuit e.P basis za zv sa one e.rank e.table
  have mE₀ : IU4101.Matrix M.omega M.empty := empty_matrix M
  obtain ⟨E,L,mE,mL,f,g⟩ := IU4101CircuitUnion.actual_union M.empty L₀ E₁ L₁ mE₀ m₀ m₁ n₁ f₀ f₁
  obtain ⟨E',L',me',ml',wf,gen⟩ := extend E L mE mL f (next_code e) (input_code e) (new_code e) (next_down e)
  refine ⟨E',L',me',ml',wf,fun x hx => ?_⟩
  obtain ⟨t₀,ev₀,r₀⟩ := g₀ x hx
  obtain ⟨t₁,ev₁,r₁⟩ := g₁ x hx
  obtain ⟨t,ev,l,u⟩ := g e.B x t₀ t₁ ev₀ ev₁
  obtain ⟨t',ev',r⟩ := gen e.B x t ev (fun a a0 => semantics e basis hx E L t a a0)
  let e' : Params M := {e with x := x}
  have obs (v i : N M) : PositiveRead e t v i ↔ Positive e' v i := by
    exact or_congr Iff.rfl (or_congr
      (exists_congr fun k => exists_congr fun n => exists_congr fun b =>
        and_congr Iff.rfl ((l _).trans (r₀ _ _ _)))
      (exists_congr fun k => exists_congr fun n =>
        and_congr Iff.rfl ((u _).trans (r₁ _ _))))
  refine ⟨t',ev',fun v w => (r _).trans ((active_read _ _ (by simp [wordGate,t3,sn])).trans
    ((word_read _ _ _ _).trans (Iff.trans ?_ (word_exact e' basis raw za sa zv one v w))))⟩
  unfold WordRead Word
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  dsimp only
  split <;> simp only [obs]

end IU4101RenderedRowCircuit
