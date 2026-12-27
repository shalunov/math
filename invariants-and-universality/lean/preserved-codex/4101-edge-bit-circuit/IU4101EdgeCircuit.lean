import IU4101EdgeArithmetic

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101DenseMixed IU4101CircuitExtension Classical
noncomputable section
namespace IU4101CircuitUnion
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 17500000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def gate (s i : N M) := cp s i

def Edges (E₀ E₁ : M.obj) (g d : N M) :=
  (lo g = 0 ∧ lo d = 0 ∧ IU4102.val E₀ (hi g).v (hi d).v) ∨
  (lo g = 1 ∧ lo d = 1 ∧ IU4102.val E₁ (hi g).v (hi d).v)

def Inputs (L₀ L₁ : M.obj) (g j : N M) :=
  (lo g = 0 ∧ IU4102.val L₀ (hi g).v j.v) ∨
  (lo g = 1 ∧ IU4102.val L₁ (hi g).v j.v)

def Truth (t₀ t₁ : M.obj) (g : N M) :=
  (lo g = 0 → M.mem (hi g).v t₀) ∧ (lo g = 1 → M.mem (hi g).v t₁)

private theorem val_code (E : M.obj) {a b : Γ → N M} (da : Num A a) (db : Num A b) :
    IU823FO.D A (fun t => IU4102.val E (a t).v (b t).v) :=
  ((da.v.ord db.v).mem (V.const E)).congr (fun _ => (val_iff _ _ _).symm)

theorem edges_code (E₀ E₁ : M.obj) : NumRel (Edges E₀ E₁) := by
  intro Γ A g d dg dd
  exact ((dg.lo.eq (Num.const 0)).and ((dd.lo.eq (Num.const 0)).and (val_code E₀ dg.hi dd.hi))).or
    ((dg.lo.eq (Num.const 1)).and ((dd.lo.eq (Num.const 1)).and (val_code E₁ dg.hi dd.hi)))

theorem inputs_code (L₀ L₁ : M.obj) : NumRel (Inputs L₀ L₁) := by
  intro Γ A g d dg dd
  exact ((dg.lo.eq (Num.const 0)).and (val_code L₀ dg.hi dd)).or
    ((dg.lo.eq (Num.const 1)).and (val_code L₁ dg.hi dd))

theorem truth_code {t₀ t₁ : Γ → M.obj} {g : Γ → N M}
    (d₀ : V A t₀) (d₁ : V A t₁) (dg : Num A g) :
    IU823FO.D A (fun t => Truth (t₀ t) (t₁ t) (g t)) :=
  ((dg.lo.eq (Num.const 0)).imp (dg.hi.v.mem d₀)).and ((dg.lo.eq (Num.const 1)).imp (dg.hi.v.mem d₁))

theorem truth_left (t₀ t₁ : M.obj) (i : N M) : Truth t₀ t₁ (gate 0 i) ↔ M.mem i.v t₀ := by
  simp [Truth,gate,nz.symm]

theorem truth_right (t₀ t₁ : M.obj) (i : N M) : Truth t₀ t₁ (gate 1 i) ↔ M.mem i.v t₁ := by
  simp [Truth,gate,nz]

private theorem minimal_on_sheet {E E' : M.obj} (wf : IU4101.Founded M.omega E)
    (me : IU4101.Matrix M.omega E') (U : M.obj) (s i : N M) (im : M.mem (gate s i).v U)
    (compat : ∀ a b : N M, IU4102.val E' (gate s a).v b.v → lo b = s ∧ IU4102.val E a.v (hi b).v) :
    ∃ a, M.mem a U ∧ ∀ b, IU4102.val E' a b → ¬ M.mem b U := by
  let P := IU311Internal.cut M M.omega (fun k => M.mem (gate s (asN M k)).v U)
  let code := (((Num.const s).cp (Num.norm (V.root M))).v.mem (V.const U))
  have sub : M.sub P M.omega := fun k p => ((IU311Internal.mem_cut _ code k).mp p).1
  have mem (a : N M) : M.mem a.v P ↔ M.mem (gate s a).v U := by
    unfold P gate
    rw [IU311Internal.mem_cut _ code,and_iff_right a.ok,asN_v]
  obtain ⟨a,h,min⟩ := wf P sub (fun no => no i.v ((mem i).mpr im))
  let q : N M := ⟨a,sub a h⟩
  refine ⟨(gate s q).v,(mem q).mp h,fun b e bm => ?_⟩
  let r : N M := ⟨b,(IU4101.matrixType me e).2⟩
  obtain ⟨tag,edge⟩ := compat q r e
  have eq : gate s (hi r) = r := by unfold gate; rw [←tag,pair_split]
  exact min (hi r).v edge ((mem _).mpr (eq.symm ▸ bm))

theorem mixed_foundation {E₀ E₁ E : M.obj} (m : IU4101.Matrix M.omega E)
    (f₀ : IU4101.Founded M.omega E₀) (f₁ : IU4101.Founded M.omega E₁)
    (read : ∀ g d : N M, IU4102.val E g.v d.v ↔ Edges E₀ E₁ g d) :
    IU4101.Founded M.omega E := by
  intro U sub nonempty
  by_cases left : ∃ i : N M, M.mem (gate 0 i).v U
  · obtain ⟨i,im⟩ := left
    apply minimal_on_sheet f₀ m U 0 i im
    intro a b h
    exact (by simpa [Edges,gate,nz.symm] using (read _ _).mp h :
      lo b = 0 ∧ IU4102.val E₀ a.v (hi b).v)
  by_cases right : ∃ i : N M, M.mem (gate 1 i).v U
  · obtain ⟨i,im⟩ := right
    apply minimal_on_sheet f₁ m U 1 i im
    intro a b h
    exact (by simpa [Edges,gate,nz] using (read _ _).mp h :
      lo b = 1 ∧ IU4102.val E₁ a.v (hi b).v)
  obtain ⟨x,h⟩ := Classical.not_forall.mp nonempty
  have mem : M.mem x U := Classical.byContradiction h
  let i : N M := ⟨x,sub _ mem⟩
  refine ⟨x,mem,fun b e _ => ?_⟩
  let j : N M := ⟨b,(IU4101.matrixType m e).2⟩
  rcases (read i j).mp e with ⟨eq,_,_⟩|⟨eq,_,_⟩
  · have p : gate 0 (hi i) = i := by unfold gate; rw [←eq,pair_split]
    exact left ⟨_,p.symm ▸ (show M.mem i.v U from mem)⟩
  · have p : gate 1 (hi i) = i := by unfold gate; rw [←eq,pair_split]
    exact right ⟨_,p.symm ▸ (show M.mem i.v U from mem)⟩

private theorem eval_at_named_sheet {E L Et Lt R x t t' : M.obj}
    (s i : N M) (mE : IU4101.Matrix M.omega E) (mL : IU4101.Matrix M.omega L)
    (mEt : IU4101.Matrix M.omega Et) (mLt : IU4101.Matrix M.omega Lt)
    (ev : IU4101.Eval M.omega R E L x t)
    (rd : ∀ j : N M, M.mem (gate s j).v t' ↔ M.mem j.v t)
    (inp : ∀ j : N M, IU4102.val Lt (gate s i).v j.v ↔ IU4102.val L i.v j.v)
    (edg : ∀ j : N M, IU4102.val Et (gate s i).v j.v ↔ lo j = s ∧ IU4102.val E i.v (hi j).v) :
    M.mem (gate s i).v t' ↔
      (¬∃ j, IU4102.val Lt (gate s i).v j ∧ IU4102.row R j x) ∧
      (¬∃ j, IU4102.val Et (gate s i).v j ∧ M.mem j t') := by
  have a :
      (∃ j, IU4102.val Lt (gate s i).v j ∧ IU4102.row R j x) ↔
      ∃ j, IU4102.val L i.v j ∧ IU4102.row R j x := by
    constructor
    · rintro ⟨j,l,h⟩
      exact ⟨j,(inp ⟨j,(IU4101.matrixType mLt l).2⟩).mp l,h⟩
    · rintro ⟨j,l,h⟩
      exact ⟨j,(inp ⟨j,(IU4101.matrixType mL l).2⟩).mpr l,h⟩
  have b :
      (∃ j, IU4102.val Et (gate s i).v j ∧ M.mem j t') ↔
      ∃ j, IU4102.val E i.v j ∧ M.mem j t := by
    constructor
    · rintro ⟨j,l,h⟩
      let k : N M := ⟨j,(IU4101.matrixType mEt l).2⟩
      obtain ⟨tag,e⟩ := (edg k).mp l
      have val : gate s (hi k) = k := by unfold gate; rw [←tag,pair_split]
      exact ⟨(hi k).v,e,(rd _).mp (val.symm ▸ h)⟩
    · rintro ⟨j,l,h⟩
      let k : N M := ⟨j,(IU4101.matrixType mE l).2⟩
      exact ⟨(gate s k).v,(edg _).mpr ⟨lo_cp _ _,(hi_cp _ _).symm ▸ l⟩,(rd _).mpr h⟩
  exact (rd i).trans ((ev.2 _ i.ok).trans (and_congr (not_congr a.symm) (not_congr b.symm)))

/-- One actual founded circuit contains two independent existing rooted
    families as distinct numeric sheets, with exact simultaneous reads. -/
theorem actual_union (E₀ L₀ E₁ L₁ : M.obj)
    (me₀ : IU4101.Matrix M.omega E₀) (ml₀ : IU4101.Matrix M.omega L₀)
    (me₁ : IU4101.Matrix M.omega E₁) (ml₁ : IU4101.Matrix M.omega L₁)
    (f₀ : IU4101.Founded M.omega E₀) (f₁ : IU4101.Founded M.omega E₁) :
    ∃ E L, IU4101.Matrix M.omega E ∧ IU4101.Matrix M.omega L ∧ IU4101.Founded M.omega E ∧
      ∀ R x t₀ t₁, IU4101.Eval M.omega R E₀ L₀ x t₀ → IU4101.Eval M.omega R E₁ L₁ x t₁ →
        ∃ t, IU4101.Eval M.omega R E L x t ∧
          (∀ i : N M, M.mem (gate 0 i).v t ↔ M.mem i.v t₀) ∧
          ∀ i : N M, M.mem (gate 1 i).v t ↔ M.mem i.v t₁ := by
  obtain ⟨E,mE,ed⟩ := IU4101Dictionary.actual_matrix (Edges E₀ E₁) (edges_code E₀ E₁)
  obtain ⟨L,mL,ip⟩ := IU4101Dictionary.actual_matrix (Inputs L₀ L₁) (inputs_code L₀ L₁)
  refine ⟨E,L,mE,mL,mixed_foundation mE f₀ f₁ ed,fun R x t₀ t₁ e₀ e₁ => ?_⟩
  obtain ⟨t,tt⟩ := sep M.omega (truth_code (V.const t₀) (V.const t₁) (Num.norm (V.root M)))
  have r (i : N M) : M.mem i.v t ↔ Truth t₀ t₁ i := by rw [tt,and_iff_right i.ok,asN_v]
  have l (i : N M) : M.mem (gate 0 i).v t ↔ M.mem i.v t₀ := (r _).trans (truth_left _ _ _)
  have h (i : N M) : M.mem (gate 1 i).v t ↔ M.mem i.v t₁ := (r _).trans (truth_right _ _ _)
  refine ⟨t,⟨fun i im => ((tt i).mp im).1,fun i io => ?_⟩,l,h⟩
  let g : N M := ⟨i,io⟩
  by_cases e : lo g = 0
  · have p : gate 0 (hi g) = g := by unfold gate; rw [←e,pair_split]
    have sem := eval_at_named_sheet 0 (hi g) me₀ ml₀ mE mL e₀ l
      (fun j => (ip _ _).trans (by simp [Inputs,gate,nz.symm]))
      (fun j => (ed _ _).trans (by simp [Edges,gate,nz.symm]))
    have q : (gate 0 (hi g)).v = i := congrArg N.v p
    rwa [q] at sem
  by_cases e' : lo g = 1
  · have p : gate 1 (hi g) = g := by unfold gate; rw [←e',pair_split]
    have sem := eval_at_named_sheet 1 (hi g) me₁ ml₁ mE mL e₁ h
      (fun j => (ip _ _).trans (by simp [Inputs,gate,nz]))
      (fun j => (ed _ _).trans (by simp [Edges,gate,nz]))
    have q : (gate 1 (hi g)).v = i := congrArg N.v p
    rwa [q] at sem
  have always : M.mem i t := (r g).mpr ⟨fun a => (e a).elim,fun a => (e' a).elim⟩
  refine ⟨fun _ => ⟨?_,?_⟩,fun _ => always⟩
  · rintro ⟨j,l,_⟩
    exact ((ip g (⟨j,(IU4101.matrixType mL l).2⟩ : N M)).mp l).elim
      (fun a => e a.1) (fun a => e' a.1)
  · rintro ⟨j,v,_⟩
    exact ((ed g (⟨j,(IU4101.matrixType mE v).2⟩ : N M)).mp v).elim
      (fun a => e a.1) (fun a => e' a.1)

end IU4101CircuitUnion

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawNameCircuit
open IU4101FirstSuccessorRestriction IU4101FirstSuccessorObservation IU4101SymbolEqualityCircuit
open IU4101BottomRecords IU4101PackedEquality IU4101EdgeArithmetic IU4101MaskEqualityCircuit
open IU4101CircuitExtension IU4101DenseMixed Classical
open IU4101SuccessorCircuit (found t2 t3 t4 t5 actual_successor_membership_circuit)
noncomputable section
namespace IU4101EdgeCircuit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 19000000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def nameGate (i j : N M) := IU4101CircuitUnion.gate 0 (symbolEq (markerName i) (markerName j))
def memberGate (i j : N M) := IU4101CircuitUnion.gate 1 (found i j)

def nameRead (t : M.obj) (i j : N M) := M.mem (nameGate i j).v t
def memberRead (t : M.obj) (i j : N M) := M.mem (memberGate i j).v t

def noName (i j : N M) := cp 1 (cp i j)
def noMember (i j : N M) := cp (t2 M) (cp i j)
def transcriptGate (a b v w : N M) := cp (t3 M) (cp a (cp b (cp v w)))
def noTranscript (a b : N M) := cp (t4 M) (cp a b)
def edgeGate (a b : N M) := cp (t5 M) (cp a b)

def cutoff (a b : N M) := S (cp a b)
def tableTest (table : Real M) (r a b v w : N M) :=
  bit table (oracleAddress (numericalNames (cutoff a b) v) (numericalMembers (cutoff a b) w) r a b) = 1

def Good (t : M.obj) (table : Real M) (r a b v w : N M) :=
  tableTest table r a b v w ∧
    ∀ i j : N M, i < cutoff a b → j < cutoff a b →
      (reply v i j ↔ nameRead t i j) ∧ (reply w i j ↔ memberRead t i j)

def decode (g : N M) := hi (hi g)

def NewEdges (g d : N M) :=
  let p := lo (hi g)
  let q := hi (hi g)
  let b := lo q
  let v := lo (hi q)
  let w := hi (hi q)
  (lo g = 1 ∧ d = old (nameGate p q)) ∨
  (lo g = t2 M ∧ d = old (memberGate p q)) ∨
  (lo g = t3 M ∧ ∃ i j : N M, i < cutoff p b ∧ j < cutoff p b ∧
    ((reply v i j ∧ d = noName i j) ∨ (¬ reply v i j ∧ d = old (nameGate i j)) ∨
     (reply w i j ∧ d = noMember i j) ∨ (¬ reply w i j ∧ d = old (memberGate i j)))) ∨
  (lo g = t4 M ∧ ∃ v' w' : N M, d = transcriptGate p q v' w') ∨
  (lo g = t5 M ∧ d = noTranscript p q)

def NewInputs (table : Real M) (r : N M) (g w : N M) :=
  lo g = t3 M ∧ ¬ tableTest table r (lo (hi g)) (lo (decode g))
    (lo (hi (decode g))) (hi (hi (decode g))) ∧ w = topWord M

def NewTruth (table : Real M) (r : N M) (t : M.obj) (g : N M) :=
  let p := lo (hi g)
  let q := hi (hi g)
  (lo g = 1 → ¬ nameRead t p q) ∧
  (lo g = t2 M → ¬ memberRead t p q) ∧
  (lo g = t3 M → Good t table r p (lo q) (lo (hi q)) (hi (hi q))) ∧
  (lo g = t4 M → ¬ ∃ v w, Good t table r p q v w) ∧
  (lo g = t5 M → ∃ v w, Good t table r p q v w)

private theorem reply_code {t i j : Γ → N M} (dt : Num A t) (di : Num A i) (dj : Num A j) :
    IU823FO.D A (fun a => reply (t a) (i a) (j a)) :=
  (dt.look (di.cp dj)).eq (Num.const 1)

private theorem name_gate_code {i j : Γ → N M} (di : Num A i) (dj : Num A j) :
    Num A (fun a => nameGate (i a) (j a)) :=
  (Num.const 0).cp ((Num.const (t4 M)).cp (((Num.const 0).cp di).s.cp ((Num.const 0).cp dj).s))

private theorem member_gate_code {i j : Γ → N M} (di : Num A i) (dj : Num A j) :
    Num A (fun a => memberGate (i a) (j a)) :=
  (Num.const 1).cp ((Num.const (t5 M)).cp (di.cp dj))

private theorem table_test_code (table : Real M) (r : N M) {a b v w : Γ → N M}
    (da : Num A a) (db : Num A b) (dv : Num A v) (dw : Num A w) :
    IU823FO.D A (fun x => tableTest table r (a x) (b x) (v x) (w x)) :=
  let n := (da.cp db).s
  ((RV.const table).bit.call (oracle_address_code (numerical_names_code n dv)
    (numerical_members_code n dw) (Num.const r) da db)).eq (Num.const 1)

theorem new_edges_code : NumRel (M:=M) NewEdges := by
  intro Γ A g d dg dd
  let p := dg.hi.lo
  let q := dg.hi.hi
  apply IU823FO.D.or
  · exact (dg.lo.eq (Num.const 1)).and (dd.eq ((Num.const 0).cp (name_gate_code p q)))
  apply IU823FO.D.or
  · exact (dg.lo.eq (Num.const (t2 M))).and (dd.eq ((Num.const 0).cp (member_gate_code p q)))
  apply IU823FO.D.or
  · apply IU823FO.D.and (dg.lo.eq (Num.const (t3 M)))
    apply IU823FO.D.exN
    apply IU823FO.D.exN
    let i := (Num.norm (V.last A)).up
    let j := Num.norm (V.last A.up)
    let n := (p.up.up.cp q.up.up.lo).s
    let v := q.up.up.hi.lo
    let w := q.up.up.hi.hi
    let nameYes := reply_code v i j
    let memberYes := reply_code w i j
    exact (i.lt n).and ((j.lt n).and
      ((nameYes.and (dd.up.up.eq ((Num.const 1).cp (i.cp j)))).or
        ((nameYes.neg.and (dd.up.up.eq ((Num.const 0).cp (name_gate_code i j)))).or
        ((memberYes.and (dd.up.up.eq ((Num.const (t2 M)).cp (i.cp j)))).or
        (memberYes.neg.and (dd.up.up.eq ((Num.const 0).cp (member_gate_code i j))))))))
  apply IU823FO.D.or
  · apply IU823FO.D.and (dg.lo.eq (Num.const (t4 M)))
    apply IU823FO.D.exN
    apply IU823FO.D.exN
    exact dd.up.up.eq ((Num.const (t3 M)).cp (p.up.up.cp
      (q.up.up.cp ((Num.norm (V.last A)).up.cp (Num.norm (V.last A.up))))))
  · exact (dg.lo.eq (Num.const (t5 M))).and (dd.eq ((Num.const (t4 M)).cp (p.cp q)))

theorem new_inputs_code (table : Real M) (r : N M) : NumRel (NewInputs table r) := by
  intro Γ A g w dg dw
  exact (dg.lo.eq (Num.const (t3 M))).and ((table_test_code table r dg.hi.lo dg.hi.hi.lo
    dg.hi.hi.hi.lo dg.hi.hi.hi.hi).neg.and (dw.eq (Num.const (topWord M))))

private theorem good_code (table : Real M) (r : N M) {t : Γ → M.obj} {a b v w : Γ → N M}
    (dt : V A t) (da : Num A a) (db : Num A b) (dv : Num A v) (dw : Num A w) :
    IU823FO.D A (fun x => Good (t x) table r (a x) (b x) (v x) (w x)) := by
  apply IU823FO.D.and (table_test_code table r da db dv dw)
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  let n := (da.up.up.cp db.up.up).s
  exact (i.lt n).imp ((j.lt n).imp
    (((reply_code dv.up.up i j).iff ((name_gate_code i j).v.mem dt.up.up)).and
     ((reply_code dw.up.up i j).iff ((member_gate_code i j).v.mem dt.up.up))))

theorem new_truth_code (table : Real M) (r : N M) : TruthRel (NewTruth table r) := by
  intro Γ A t g dt dg
  let a := dg.hi.lo
  let b := dg.hi.hi
  apply IU823FO.D.and ((dg.lo.eq (Num.const 1)).imp ((name_gate_code a b).v.mem dt).neg)
  apply IU823FO.D.and ((dg.lo.eq (Num.const (t2 M))).imp ((member_gate_code a b).v.mem dt).neg)
  apply IU823FO.D.and ((dg.lo.eq (Num.const (t3 M))).imp (good_code table r dt a b.lo b.hi.lo b.hi.hi))
  have e : IU823FO.D A (fun x => ∃ v w, Good (t x) table r (lo (hi (g x))) (hi (hi (g x))) v w) := by
    apply IU823FO.D.exN
    apply IU823FO.D.exN
    exact good_code table r dt.up.up a.up.up b.up.up
      (Num.norm (V.last A)).up (Num.norm (V.last A.up))
  exact ((dg.lo.eq (Num.const (t4 M))).imp e.neg).and ((dg.lo.eq (Num.const (t5 M))).imp e)

theorem edges_down (g d : N M) (h : NewEdges g d) : lo d < lo g := by
  have a : (0 : N M) < 1 := next _
  have b : (1 : N M) < t2 M := next _
  have c : t2 M < t3 M := next _
  have e : t3 M < t4 M := next _
  have f : t4 M < t5 M := next _
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,i,j,_,_,⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩⟩|⟨h,v,w,rfl⟩|⟨h,rfl⟩
  · simpa only [old,lo_cp,h] using a
  · simpa only [old,lo_cp,h] using IU823FO.trans a b
  · simpa only [noName,lo_cp,h] using IU823FO.trans b c
  · simpa only [old,lo_cp,h] using IU823FO.trans a (IU823FO.trans b c)
  · simpa only [noMember,lo_cp,h] using c
  · simpa only [old,lo_cp,h] using IU823FO.trans a (IU823FO.trans b c)
  · simpa only [transcriptGate,lo_cp,h] using e
  · simpa only [noTranscript,lo_cp,h] using f

private theorem succ_eq (i j : N M) : S i = S j ↔ i = j := ⟨injS,congrArg S⟩
private theorem zero_ne_succ (i : N M) : (0 : N M) ≠ S i := (sn i).symm
private theorem one_eq_succ (i : N M) : (1 : N M) = S i ↔ i = 0 :=
  (succ_eq (0 : N M) i).trans eq_comm
private theorem succ_eq_one (i : N M) : S i = (1 : N M) ↔ i = 0 := succ_eq i 0
attribute [local simp] succ_eq zero_ne_succ one_eq_succ succ_eq_one sn nz

theorem no_name_read (table : Real M) (r : N M) (t : M.obj) (i j : N M) :
    Truth (NewTruth table r) t (noName i j) ↔ ¬ nameRead t i j := by
  simp [Truth,NewTruth,noName,t2,t3,t4,t5]

theorem no_member_read (table : Real M) (r : N M) (t : M.obj) (i j : N M) :
    Truth (NewTruth table r) t (noMember i j) ↔ ¬ memberRead t i j := by
  simp [Truth,NewTruth,noMember,t2,t3,t4,t5]

theorem transcript_read (table : Real M) (r : N M) (t : M.obj) (a b v w : N M) :
    Truth (NewTruth table r) t (transcriptGate a b v w) ↔ Good t table r a b v w := by
  simp [Truth,NewTruth,transcriptGate,t2,t3,t4,t5]

theorem no_transcript_read (table : Real M) (r : N M) (t : M.obj) (a b : N M) :
    Truth (NewTruth table r) t (noTranscript a b) ↔ ¬ ∃ v w, Good t table r a b v w := by
  simp [Truth,NewTruth,noTranscript,t2,t3,t4,t5]

theorem edge_read (table : Real M) (r : N M) (t : M.obj) (a b : N M) :
    Truth (NewTruth table r) t (edgeGate a b) ↔ ∃ v w, Good t table r a b v w := by
  simp [Truth,NewTruth,edgeGate,t2,t3,t4,t5]

private theorem names_conj (table : Real M) (r : N M) (E t : M.obj) (g : N M)
    (h : lo g = t3 M) (a b v w : N M)
    (ha : lo (hi g) = a) (hb : lo (hi (hi g)) = b)
    (hv : lo (hi (hi (hi g))) = v) (hw : hi (hi (hi (hi g))) = w) :
    (¬ EdgeHit E t NewEdges (NewTruth table r) g) ↔
      ∀ i j : N M, i < cutoff a b → j < cutoff a b →
        (reply v i j ↔ nameRead t i j) ∧ (reply w i j ↔ memberRead t i j) := by
  have ed (d : N M) : Edges E NewEdges g d ↔
      ∃ i j : N M, i < cutoff a b ∧ j < cutoff a b ∧
        ((reply v i j ∧ d = noName i j) ∨
         (¬ reply v i j ∧ d = old (nameGate i j)) ∨
         (reply w i j ∧ d = noMember i j) ∨
         (¬ reply w i j ∧ d = old (memberGate i j))) := by
    unfold Edges NewEdges
    simp [ha,hb,hv,hw,h,t2,t3,t4,t5]
  constructor
  · intro r i j il jl
    refine ⟨⟨fun y => ?_,fun y => ?_⟩,⟨fun y => ?_,fun y => ?_⟩⟩
    · exact Classical.byContradiction (fun n => r ⟨_,(ed _).mpr
        ⟨i,j,il,jl,.inl ⟨y,rfl⟩⟩,(no_name_read _ _ _ _ _).mpr n⟩)
    · exact Classical.byContradiction (fun n => r ⟨_,(ed _).mpr
        ⟨i,j,il,jl,.inr (.inl ⟨n,rfl⟩)⟩,(old_read _ _ _).mpr y⟩)
    · exact Classical.byContradiction (fun n => r ⟨_,(ed _).mpr
        ⟨i,j,il,jl,.inr (.inr (.inl ⟨y,rfl⟩))⟩,(no_member_read _ _ _ _ _).mpr n⟩)
    · exact Classical.byContradiction (fun n => r ⟨_,(ed _).mpr
        ⟨i,j,il,jl,.inr (.inr (.inr ⟨n,rfl⟩))⟩,(old_read _ _ _).mpr y⟩)
  · rintro h ⟨d,e,f⟩
    obtain ⟨i,j,il,jl,⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩⟩ := (ed d).mp e
    · exact (no_name_read _ _ _ _ _).mp f ((h i j il jl).1.mp q)
    · exact q ((h i j il jl).1.mpr ((old_read _ _ _).mp f))
    · exact (no_member_read _ _ _ _ _).mp f ((h i j il jl).2.mp q)
    · exact q ((h i j il jl).2.mpr ((old_read _ _ _).mp f))

theorem gate_semantics (P : RawPlan M) {C R x : M.obj} (basis : Refined P C R) (hx : M.mem x P.X)
    (E L t : M.obj) (table : Real M) (r g : N M) (g0 : lo g ≠ 0) :
    NewTruth table r t g ↔ ¬ TestHit L R x (NewInputs table r) g ∧ ¬ EdgeHit E t NewEdges (NewTruth table r) g := by
  let p := lo (hi g)
  let q := hi (hi g)
  have ed (d : N M) : Edges E NewEdges g d ↔ NewEdges g d := by simp [Edges,g0]
  have ip (d : N M) : Inputs L (NewInputs table r) g d ↔ NewInputs table r g d := by simp [Inputs,g0]
  have top : IU4102.row R (topWord M).v x := (top_word_rows P basis _).mpr hx
  have no (h : lo g ≠ t3 M) : ¬ TestHit L R x (NewInputs table r) g := by
    rintro ⟨d,a,_⟩
    exact h ((ip d).mp a).1
  by_cases h1 : lo g = 1
  · have re : NewTruth table r t g ↔ ¬ nameRead t p q := by simp [NewTruth,p,q,h1,t2,t3,t4,t5]
    have ei : EdgeHit E t NewEdges (NewTruth table r) g ↔ nameRead t p q := by
      constructor
      · rintro ⟨d,a,b⟩
        have eq : d = old (nameGate p q) := by simpa [NewEdges,p,q,h1,t2,t3,t4,t5] using (ed _).mp a
        exact (old_read _ _ _).mp (eq ▸ b)
      · intro h
        exact ⟨_,(ed _).mpr (.inl ⟨h1,rfl⟩),(old_read _ _ _).mpr h⟩
    rw [and_iff_right (no (fun e => sn _ ((one_eq_succ (t2 M)).mp (h1.symm.trans e)))),re,ei]
  by_cases h2 : lo g = t2 M
  · have re : NewTruth table r t g ↔ ¬ memberRead t p q := by simp [NewTruth,p,q,h2,t2,t3,t4,t5]
    have ei : EdgeHit E t NewEdges (NewTruth table r) g ↔ memberRead t p q := by
      constructor
      · rintro ⟨d,a,b⟩
        have eq : d = old (memberGate p q) := by simpa [NewEdges,p,q,h2,t2,t3,t4,t5] using (ed _).mp a
        exact (old_read _ _ _).mp (eq ▸ b)
      · intro h
        exact ⟨_,(ed _).mpr (.inr (.inl ⟨h2,rfl⟩)),(old_read _ _ _).mpr h⟩
    rw [and_iff_right (no (fun e => (ne_of_lt (next (t2 M))) (h2.symm.trans e))),re,ei]
  by_cases h3 : lo g = t3 M
  · have re : NewTruth table r t g ↔ Good t table r p (lo q) (lo (hi q)) (hi (hi q)) := by
      simp [NewTruth,p,q,h3,t2,t3,t4,t5]
    have test : TestHit L R x (NewInputs table r) g ↔
      ¬ tableTest table r p (lo q) (lo (hi q)) (hi (hi q)) := by
      constructor
      · rintro ⟨d,a,b⟩
        exact ((ip d).mp a).2.1
      · intro h
        exact ⟨_,(ip _).mpr ⟨h3,h,rfl⟩,top⟩
    rw [test,re,names_conj table r E t g h3 p (lo q) (lo (hi q)) (hi (hi q)) rfl rfl rfl rfl]
    exact and_congr_left fun _ => ⟨fun a b => b a,Classical.byContradiction⟩
  by_cases h4 : lo g = t4 M
  · have re : NewTruth table r t g ↔ ¬ ∃ v w, Good t table r p q v w := by
      simp [NewTruth,p,q,h4,t2,t3,t4,t5]
    have e (d : N M) : NewEdges g d ↔ ∃ v w, d = transcriptGate p q v w := by
      simp [NewEdges,p,q,h4,t2,t3,t4,t5]
    have ei : EdgeHit E t NewEdges (NewTruth table r) g ↔ ∃ v w, Good t table r p q v w := by
      constructor
      · rintro ⟨d,a,b⟩
        obtain ⟨v,w,rfl⟩ := (e d).mp ((ed d).mp a)
        exact ⟨v,w,(transcript_read _ _ _ _ _ _ _).mp b⟩
      · rintro ⟨v,w,a⟩
        exact ⟨_,(ed _).mpr ((e _).mpr ⟨v,w,rfl⟩),(transcript_read _ _ _ _ _ _ _).mpr a⟩
    rw [and_iff_right (no h3),re,ei]
  by_cases h5 : lo g = t5 M
  · have re : NewTruth table r t g ↔ ∃ v w, Good t table r p q v w := by
      simp [NewTruth,p,q,h5,t2,t3,t4,t5]
    have e (d : N M) : NewEdges g d ↔ d = noTranscript p q := by
      simp [NewEdges,p,q,h5,t2,t3,t4,t5]
    have ei : EdgeHit E t NewEdges (NewTruth table r) g ↔ ¬ ∃ v w, Good t table r p q v w := by
      constructor
      · rintro ⟨d,a,b⟩
        rw [(e d).mp ((ed d).mp a)] at b
        exact (no_transcript_read _ _ _ _ _).mp b
      · intro h
        exact ⟨_,(ed _).mpr ((e _).mpr rfl),(no_transcript_read _ _ _ _ _).mpr h⟩
    rw [and_iff_right (no h3),re,ei]
    exact ⟨fun h k => k h,Classical.byContradiction⟩
  · simp [NewTruth,h1,h2,h3,h4,h5]
    refine ⟨no h3,?_⟩
    rintro ⟨d,a,_⟩
    have n := (ed d).mp a
    simp [NewEdges,h1,h2,h3,h4,h5] at n

/-- All restricted-table edge bits now have a single fixed actual Borel
    circuit on the unchanged original raw signed carrier. The circuit
    uses the genuine finite semantic transcript with strictly descending
    dependencies, not an arbitrary model-internal predicate as an atom. -/
theorem actual_edge_bit_circuit (P : RawPlan M) {C R z s : M.obj}
    (basis : Refined P C R) (za : M.mem z P.a) (zv : IU4102.void z)
    (sa : M.mem s P.a) (one : IU4102.succ z s) (rank : N M) (table : Real M) :
    ∃ E L, IU4101.Matrix M.omega E ∧ IU4101.Matrix M.omega L ∧ IU4101.Founded M.omega E ∧
      ∀ x, M.mem x P.X → ∃ t, IU4101.Eval M.omega R E L x t ∧
        ∀ a b : N M, M.mem (edgeGate a b).v t ↔
          bit table (edgeIndex z s x rank a b) = 1 := by
  obtain ⟨E₀,L₀,mE₀,mL₀,f₀,go₀⟩ := actual_symbol_equality_circuit P basis za zv sa one
  obtain ⟨E₁,L₁,mE₁,mL₁,f₁,go₁⟩ := actual_successor_membership_circuit P basis za zv sa one
  obtain ⟨E,L,mE,mL,f,go⟩ := IU4101CircuitUnion.actual_union E₀ L₀ E₁ L₁ mE₀ mL₀ mE₁ mL₁ f₀ f₁
  obtain ⟨E',L',me',ml',well,gen⟩ := extend E L mE mL f new_edges_code
    (new_inputs_code table rank) (new_truth_code table rank) edges_down
  refine ⟨E',L',me',ml',well,fun x hx => ?_⟩
  obtain ⟨t₀,v₀,ex₀⟩ := go₀ x hx
  obtain ⟨t₁,v₁,ex₁⟩ := go₁ x hx
  obtain ⟨t,et,q₀,q₁⟩ := go R x t₀ t₁ v₀ v₁
  obtain ⟨t',ev,rd⟩ := gen R x t et (gate_semantics P basis hx E L t table rank)
  refine ⟨t',ev,fun a b => (rd _).trans ((edge_read table rank t a b).trans ?_)⟩
  have t0 (i j : N M) : nameRead t i j ↔ names t₀ i j := q₀ _
  have t1 (i j : N M) : memberRead t i j ↔ foundIn t₁ i j := q₁ _
  have witness :
      (∃ v w, Good t table rank a b v w) ↔ bit table (oracleAddress t₀ t₁ rank a b) = 1 := by
    have ht := address_transcript t₀ t₁ table rank a b
    dsimp only at ht
    rw [ht]
    apply exists_congr
    intro v
    apply exists_congr
    intro w
    unfold Good tableTest
    exact ⟨fun ⟨k,h⟩ => ⟨fun i j ih jh =>
      ⟨((h i j ih jh).1).trans (t0 i j),((h i j ih jh).2).trans (t1 i j)⟩,k⟩,
      fun ⟨h,k⟩ => ⟨k,fun i j ih jh =>
      ⟨((h i j ih jh).1).trans (t0 i j).symm,((h i j ih jh).2).trans (t1 i j).symm⟩⟩⟩
  exact witness.trans (by rw [oracle_address_exact ex₀ ex₁])

end IU4101EdgeCircuit
