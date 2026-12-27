import IU4101RawPrefixCircuit
import IU4101NumericStages

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101BottomWords IU4101BottomRecords IU4101BottomFiniteCode IU4101BottomCertificates
open IU4101RawNameCircuit IU4101RawPrefixCircuit IU4101NumericStages IU4101WitnessedExtension
open IU4101AnchoredBoard IU4101DenseMixed Classical
noncomputable section
namespace IU4101StageCircuit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 14000000
set_option maxRecDepth 9000
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def t2 (M : Model.{u}) : N M := S 1
def t3 (M : Model.{u}) : N M := S (t2 M)
def t4 (M : Model.{u}) : N M := S (t3 M)
def t5 (M : Model.{u}) : N M := S (t4 M)
def t6 (M : Model.{u}) : N M := S (t5 M)

def eqGate (u v : N M) := cp 0 (cp u v)
def bitGate (i n b : N M) := cp 1 (cp i (cp n b))
def neqGate (u v : N M) := cp (t2 M) (cp u v)
def noCover (i v : N M) := cp (t3 M) (cp i v)
def captureGate (v q : N M) := cp (t4 M) (cp v q)
def noWitness (i v : N M) := cp (t5 M) (cp i v)
def stageGate (i w v : N M) := cp (t6 M) (cp i (cp w v))

def StaticOK (i w v : N M) :=
  LegalSlots v ∧ isSlot v (S i) ∧ ∀ k : N M, isSlot w k → isSlot v k

def CapturesSlots (v q : N M) := ∀ j : N M, j < lo q → isSlot v (lo (look q j))

def Edges (Q : M.obj) (g c : N M) : Prop :=
  let i := lo (hi g)
  let p := hi (hi g)
  (lo g = t2 M ∧ c = eqGate i p) ∨
  (lo g = t3 M ∧ ∃ k : N M, isSlot p k ∧ c = eqGate i (selection p k)) ∨
  (lo g = t4 M ∧ ∃ j k : N M, j < lo p ∧ k < lo (hi (look p j)) ∧
    c = bitGate (selection i (lo (look p j))) k (opposite (look (hi (look p j)) k))) ∨
  (lo g = t5 M ∧ ∃ q : N M, M.mem (cp i q).v (witnessBank (tailDomain M) Q) ∧ c = captureGate p q) ∨
  (lo g = t6 M ∧
    (c = noCover i (hi p) ∨ c = noWitness i (hi p) ∨
      (∃ a b : N M, isSlot (hi p) a ∧ isSlot (hi p) b ∧ a ≠ b ∧
        c = eqGate (selection (hi p) a) (selection (hi p) b)) ∨
      ∃ a : N M, isSlot (lo p) a ∧ c = neqGate (selection (lo p) a) (selection (hi p) a)))

def Inputs (P : RawPlan M) (z P₀ : M.obj) (g b : N M) : Prop :=
  (lo g = 0 ∧ InlinePayloadViolation P z (hi g) b) ∨
  (lo g = 1 ∧ wrongPoolPrefix P z P₀ (hi g) b) ∨
  (lo g = t4 M ∧ b = topWord M ∧ ¬ CapturesSlots (lo (hi g)) (hi (hi g))) ∨
  (lo g = t6 M ∧ b = topWord M ∧ ¬ StaticOK (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g))))

def Truth (P₀ z X Q : M.obj) (g : N M) : Prop :=
  let i := lo (hi g)
  let p := hi (hi g)
  (lo g = 0 → outputAt P₀ z X i = outputAt P₀ z X p) ∧
  (lo g = 1 → bit (view M (outputAt P₀ z X i)) (lo p) = IU823FO.bool (hi p)) ∧
  (lo g = t2 M → outputAt P₀ z X i ≠ outputAt P₀ z X p) ∧
  (lo g = t3 M → ¬ ∃ k : N M, isSlot p k ∧ outputAt P₀ z X i = outputAt P₀ z X (selection p k)) ∧
  (lo g = t4 M → NumCaptures P₀ z X p i) ∧
  (lo g = t5 M → ¬ ∃ q : N M, M.mem (cp i q).v (witnessBank (tailDomain M) Q) ∧ NumCaptures P₀ z X q p) ∧
  (lo g = t6 M → NumericStage P₀ z X Q i (lo p) (hi p))

theorem selection_code {w i : Γ → N M} (dw : Num A w) (di : Num A i) :
    Num A (fun t => selection (w t) (i t)) := (dw.look (position_code dw di)).hi

theorem captures_slots_code {v q : Γ → N M} (dv : Num A v) (dq : Num A q) :
    D A (fun t => CapturesSlots (v t) (q t)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt dq.up.lo).imp (is_slot_code dv.up (dq.up.look j).lo)

theorem legal_slots_code {v : Γ → N M} (dv : Num A v) :
    D A (fun t => LegalSlots (v t)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt dv.up.lo).imp (((dv.up.look j).lo.eq (Num.const 0)).neg)

theorem static_code {i w v : Γ → N M} (di : Num A i) (dw : Num A w) (dv : Num A v) :
    D A (fun t => StaticOK (i t) (w t) (v t)) := by
  apply D.and (legal_slots_code dv)
  apply D.and (is_slot_code dv di.s)
  apply D.allN
  let j := Num.norm (V.last A)
  exact (is_slot_code dw.up j).imp (is_slot_code dv.up j)

theorem inputs_code (P : RawPlan M) (z P₀ : M.obj) {g b : Γ → N M}
    (dg : Num A g) (db : Num A b) :
    D A (fun t => Inputs P z P₀ (g t) (b t)) := by
  refine ((dg.lo.eq (Num.const 0)).and (payload_violation_code P z dg.hi db)).or ?_
  refine ((dg.lo.eq (Num.const 1)).and (wrong_pool_prefix_code P z P₀ dg.hi db)).or ?_
  exact (((dg.lo.eq (Num.const _)).and ((db.eq (Num.const _)).and
    (captures_slots_code dg.hi.lo dg.hi.hi).neg))).or
    ((dg.lo.eq (Num.const _)).and ((db.eq (Num.const _)).and
      (static_code dg.hi.lo dg.hi.hi.lo dg.hi.hi.hi).neg))

theorem edges_code (Q : M.obj) {g c : Γ → N M} (dg : Num A g) (dc : Num A c) :
    D A (fun t => Edges Q (g t) (c t)) := by
  let di := dg.hi.lo
  let dp := dg.hi.hi
  apply D.or
  · exact (dg.lo.eq (Num.const _)).and (dc.eq ((Num.const 0).cp (di.cp dp)))
  apply D.or
  · apply D.and (dg.lo.eq (Num.const _))
    apply D.exN
    let k := Num.norm (V.last A)
    exact (is_slot_code dp.up k).and
      (dc.up.eq ((Num.const 0).cp (di.up.cp (selection_code dp.up k))))
  apply D.or
  · apply D.and (dg.lo.eq (Num.const _))
    apply D.exN
    apply D.exN
    let j := (Num.norm (V.last A)).up
    let k := Num.norm (V.last A.up)
    let a := dp.up.up.look j
    exact (j.lt dp.lo.up.up).and ((k.lt a.hi.lo).and
      (dc.up.up.eq ((Num.const 1).cp ((selection_code di.up.up a.lo).cp
        (k.cp (opposite_code (a.hi.look k)))))))
  apply D.or
  · apply D.and (dg.lo.eq (Num.const _))
    apply D.exN
    let q := Num.norm (V.last A)
    exact ((di.up.cp q).v.mem (V.const _)).and
      (dc.up.eq ((Num.const _).cp (dp.up.cp q)))
  apply D.and (dg.lo.eq (Num.const _))
  apply D.or (dc.eq ((Num.const _).cp (di.cp dp.hi)))
  apply D.or (dc.eq ((Num.const _).cp (di.cp dp.hi)))
  apply D.or
  · apply D.exN
    apply D.exN
    let a := (Num.norm (V.last A)).up
    let b := Num.norm (V.last A.up)
    let v := dp.hi.up.up
    exact (is_slot_code v a).and ((is_slot_code v b).and ((a.eq b).neg.and
      (dc.up.up.eq ((Num.const 0).cp ((selection_code v a).cp (selection_code v b))))))
  · apply D.exN
    let a := Num.norm (V.last A)
    let w := dp.lo.up
    let v := dp.hi.up
    exact (is_slot_code w a).and (dc.up.eq ((Num.const _).cp ((selection_code w a).cp (selection_code v a))))

theorem num_captures_code {P₀ z X : Γ → M.obj} {q v : Γ → N M}
    (dP : V A P₀) (dz : V A z) (dX : V A X) (dq : Num A q) (dv : Num A v) :
    D A (fun t => NumCaptures (P₀ t) (z t) (X t) (q t) (v t)) :=
  (captures_code dq (slot_set_code dv) (mark_of_code dP dz dX dv)).congr
    (fun _ => (num_captures_iff _ _ _ _ _).symm)

theorem truth_code {P₀ z X Q : Γ → M.obj} (dP : V A P₀) (dz : V A z) (dX : V A X) (dQ : V A Q)
    {g : Γ → N M} (dg : Num A g) (raw : ∀ t, ∃ K, IU311Internal.Raw M (P₀ t) K) :
    D A (fun t => Truth (P₀ t) (z t) (X t) (Q t) (g t)) := by
  let i := dg.hi.lo
  let p := dg.hi.hi
  let r := output_at_code dP dz dX i
  let q := output_at_code dP dz dX p
  apply D.and ((dg.lo.eq (Num.const 0)).imp (r.eq q))
  apply D.and ((dg.lo.eq (Num.const 1)).imp (((RV.view r).bit.call p.lo).eq p.hi.bool))
  apply D.and ((dg.lo.eq (Num.const _)).imp (r.eq q).neg)
  refine D.and ((dg.lo.eq (Num.const _)).imp ?_) ?_
  · apply D.neg
    apply D.exN
    let k := Num.norm (V.last A)
    exact (is_slot_code p.up k).and
      (r.up.eq (output_at_code dP.up dz.up dX.up (selection_code p.up k)))
  apply D.and ((dg.lo.eq (Num.const _)).imp (num_captures_code dP dz dX p i))
  refine D.and ((dg.lo.eq (Num.const _)).imp ?_) ?_
  · apply D.neg
    apply D.exN
    let k := Num.norm (V.last A)
    exact ((i.up.cp k).v.mem (witness_bank_code (V.const _) dQ.up)).and
      (num_captures_code dP.up dz.up dX.up k p.up)
  exact (dg.lo.eq (Num.const _)).imp
    ((witnessed_stage_code dP dz dX dQ i p.lo p.hi).congr (fun t =>
      let ⟨_,r⟩ := raw t
      witnessed_stage_iff_numeric r _ _ _))

theorem tag_seq (M : Model.{u}) :
    (0 : N M) < 1 ∧ (1 : N M) < t2 M ∧ t2 M < t3 M ∧ t3 M < t4 M ∧
      t4 M < t5 M ∧ t5 M < t6 M :=
  ⟨next _,next _,next _,next _,next _,next _⟩

theorem edges_down {Q : M.obj} {g c : N M} (ed : Edges Q g c) : lo c < lo g := by
  obtain ⟨h01,h12,h23,h34,h45,h56⟩ := tag_seq M
  have h02 := IU823FO.trans h01 h12
  have h03 := IU823FO.trans h02 h23
  have h04 := IU823FO.trans h03 h34
  have h05 := IU823FO.trans h04 h45
  have h06 := IU823FO.trans h05 h56
  have h14 := IU823FO.trans (IU823FO.trans h12 h23) h34
  have h26 := IU823FO.trans (IU823FO.trans (IU823FO.trans h23 h34) h45) h56
  have h36 := IU823FO.trans (IU823FO.trans h34 h45) h56
  rcases ed with ⟨r,rfl⟩|⟨r,_,_,rfl⟩|⟨r,_,_,_,_,rfl⟩|⟨r,_,_,rfl⟩|⟨r,u⟩
  · simpa only [eqGate,lo_cp,r] using h02
  · simpa only [eqGate,lo_cp,r] using h03
  · simpa only [bitGate,lo_cp,r] using h14
  · simpa only [captureGate,lo_cp,r] using h45
  · rcases u with rfl|rfl|⟨_,_,_,_,_,rfl⟩|⟨_,_,rfl⟩
    · simpa only [noCover,lo_cp,r] using h36
    · simpa only [noWitness,lo_cp,r] using h56
    · simpa only [eqGate,lo_cp,r] using h06
    · simpa only [neqGate,lo_cp,r] using h26

theorem actual_foundation {Q E : M.obj}
    (ed : ∀ i j : N M, IU4102.val E i.v j.v ↔ Edges Q i j) :
    IU4101.Founded M.omega E := by
  intro U sub nonempty
  let Occ (l : N M) := ∃ n : N M, lo n = l ∧ M.mem n.v U
  have code : D (base M) (fun x => Occ (asN M x)) := by
    apply D.exN
    let n := Num.norm (V.last (base M))
    exact (n.lo.eq (Num.norm (V.root M)).up).and (n.v.mem (V.const U))
  obtain ⟨x,h⟩ := Classical.not_forall.mp nonempty
  have mem : M.mem x U := Classical.byContradiction h
  let i : N M := ⟨x,sub _ mem⟩
  obtain ⟨l,⟨a,ah,au⟩,minimal⟩ := IU823FO.Machine.least (P:=Occ) code ⟨lo i,i,rfl,mem⟩
  refine ⟨a.v,au,fun j v ju => ?_⟩
  let b : N M := ⟨j,sub _ ju⟩
  have down := edges_down ((ed a b).mp v)
  exact minimal (lo b) (ah ▸ down) ⟨b,rfl,ju⟩

private theorem succ_eq (i j : N M) : S i = S j ↔ i = j :=
  ⟨injS,congrArg S⟩
private theorem zero_ne_succ (i : N M) : (0 : N M) ≠ S i := (sn i).symm
private theorem one_eq_succ (i : N M) : (1 : N M) = S i ↔ i = 0 :=
  (succ_eq (0 : N M) i).trans eq_comm
private theorem succ_eq_one (i : N M) : S i = (1 : N M) ↔ i = 0 := succ_eq i 0
attribute [local simp] succ_eq zero_ne_succ one_eq_succ succ_eq_one sn nz

theorem gate_eq_read (P z X Q : M.obj) (i j : N M) :
    Truth P z X Q (eqGate i j) ↔ outputAt P z X i = outputAt P z X j := by
  simp [Truth,eqGate,t2,t3,t4,t5,t6,nz.symm]

theorem gate_bit_read (P z X Q : M.obj) (i n b : N M) :
    Truth P z X Q (bitGate i n b) ↔ bit (view M (outputAt P z X i)) n = IU823FO.bool b := by
  simp [Truth,bitGate,t2,t3,t4,t5,t6]

theorem gate_neq_read (P z X Q : M.obj) (i j : N M) :
    Truth P z X Q (neqGate i j) ↔ outputAt P z X i ≠ outputAt P z X j := by
  simp [Truth,neqGate,t2,t3,t4,t5,t6]

theorem gate_cover_read (P z X Q : M.obj) (i v : N M) :
    Truth P z X Q (noCover i v) ↔
      ¬ ∃ k : N M, isSlot v k ∧ outputAt P z X i = outputAt P z X (selection v k) := by
  simp [Truth,noCover,t2,t3,t4,t5,t6]

theorem gate_capture_read (P z X Q : M.obj) (v q : N M) :
    Truth P z X Q (captureGate v q) ↔ NumCaptures P z X q v := by
  simp [Truth,captureGate,t2,t3,t4,t5,t6]

theorem gate_witness_read (P z X Q : M.obj) (i v : N M) :
    Truth P z X Q (noWitness i v) ↔
      ¬ ∃ q : N M, M.mem (cp i q).v (witnessBank (tailDomain M) Q) ∧ NumCaptures P z X q v := by
  simp [Truth,noWitness,t2,t3,t4,t5,t6]

theorem gate_stage_read (P z X Q : M.obj) (i w v : N M) :
    Truth P z X Q (stageGate i w v) ↔ NumericStage P z X Q i w v := by
  simp [Truth,stageGate,t2,t3,t4,t5,t6]

theorem opposite_stable (b : N M) : IU823FO.bool (opposite b) = opposite b := by
  unfold opposite
  split <;> simp [IU823FO.bool]

def WrongCapture (P z X : M.obj) (v q : N M) :=
  ∃ j k : N M, j < lo q ∧ k < lo (hi (look q j)) ∧
    bit (view M (outputAt P z X (selection v (lo (look q j))))) k =
      opposite (look (hi (look q j)) k)

theorem capture_split (P z X : M.obj) (v q : N M) :
    NumCaptures P z X q v ↔ CapturesSlots v q ∧ ¬ WrongCapture P z X v q := by
  constructor
  · intro h
    exact ⟨fun j jl => (h j jl).1,fun ⟨j,k,jl,kl,b⟩ =>
      ((not_opposite_bit _ _ _).mpr ((h j jl).2 k kl)) b⟩
  · rintro ⟨h,e⟩ j jl
    exact ⟨h j jl,fun k kl => (not_opposite_bit _ _ _).mp
      (fun d => e ⟨j,k,jl,kl,d⟩)⟩

def BadStageChild (P z X Q : M.obj) (i w v : N M) :=
  (¬ ∃ j : N M, isSlot v j ∧ outputAt P z X i = outputAt P z X (selection v j)) ∨
  (¬ ∃ q : N M, M.mem (cp i q).v (witnessBank (tailDomain M) Q) ∧ NumCaptures P z X q v) ∨
  (∃ a b : N M, isSlot v a ∧ isSlot v b ∧ a ≠ b ∧
    outputAt P z X (selection v a) = outputAt P z X (selection v b)) ∨
  ∃ a : N M, isSlot w a ∧
    outputAt P z X (selection w a) ≠ outputAt P z X (selection v a)

theorem numeric_stage_split (P z X Q : M.obj) (i w v : N M) :
    NumericStage P z X Q i w v ↔ StaticOK i w v ∧ ¬ BadStageChild P z X Q i w v := by
  constructor
  · rintro ⟨l,d,e,s,h,g⟩
    refine ⟨⟨l,s,fun k hk => (e k hk).1⟩,?_⟩
    rintro (fail|fail|⟨a,b,av,bv,ab,eq⟩|⟨a,aw,ne⟩)
    · exact fail h
    · exact fail g
    · exact ab (d a b av bv eq)
    · exact ne (e a aw).2
  · rintro ⟨⟨l,s,sub⟩,h⟩
    exact ⟨l,fun a b av bv eq => Classical.byContradiction (fun ne =>
        h (.inr (.inr (.inl ⟨a,b,av,bv,ne,eq⟩)))),
      fun a aw => ⟨sub a aw,Classical.byContradiction (fun ne =>
        h (.inr (.inr (.inr ⟨a,aw,ne⟩))))⟩,s,
      Classical.byContradiction (fun e => h (.inl e)),
      Classical.byContradiction (fun e => h (.inr (.inl e)))⟩

theorem stage_children_exact (P z X Q : M.obj) (i w v : N M) :
    (∃ g : N M, Edges Q (stageGate i w v) g ∧ Truth P z X Q g) ↔ BadStageChild P z X Q i w v := by
  have hz (g : N M) :
      Edges Q (stageGate i w v) g ↔
        (g = noCover i v ∨ g = noWitness i v ∨
          (∃ a b : N M, isSlot v a ∧ isSlot v b ∧ a ≠ b ∧
            g = eqGate (selection v a) (selection v b)) ∨
          ∃ a : N M, isSlot w a ∧ g = neqGate (selection w a) (selection v a)) := by
    simp [Edges,stageGate,t2,t3,t4,t5,t6]
  constructor
  · rintro ⟨g,ed,t⟩
    rcases (hz g).mp ed with rfl|rfl|⟨a,b,av,bv,ab,rfl⟩|⟨a,aw,rfl⟩
    · exact .inl ((gate_cover_read _ _ _ _ _ _).mp t)
    · exact .inr (.inl ((gate_witness_read _ _ _ _ _ _).mp t))
    · exact .inr (.inr (.inl ⟨a,b,av,bv,ab,(gate_eq_read _ _ _ _ _ _).mp t⟩))
    · exact .inr (.inr (.inr ⟨a,aw,(gate_neq_read _ _ _ _ _ _).mp t⟩))
  · rintro (e|e|⟨a,b,av,bv,ab,e⟩|⟨a,aw,e⟩)
    · exact ⟨_,(hz _).mpr (.inl rfl),(gate_cover_read _ _ _ _ _ _).mpr e⟩
    · exact ⟨_,(hz _).mpr (.inr (.inl rfl)),(gate_witness_read _ _ _ _ _ _).mpr e⟩
    · exact ⟨_,(hz _).mpr (.inr (.inr (.inl ⟨a,b,av,bv,ab,rfl⟩))),(gate_eq_read _ _ _ _ _ _).mpr e⟩
    · exact ⟨_,(hz _).mpr (.inr (.inr (.inr ⟨a,aw,rfl⟩))),(gate_neq_read _ _ _ _ _ _).mpr e⟩

theorem capture_children_exact (P z X Q : M.obj) (v q : N M) :
    (∃ g : N M, Edges Q (captureGate v q) g ∧ Truth P z X Q g) ↔ WrongCapture P z X v q := by
  have hz (g : N M) :
      Edges Q (captureGate v q) g ↔
        ∃ j k : N M, j < lo q ∧ k < lo (hi (look q j)) ∧
          g = bitGate (selection v (lo (look q j))) k (opposite (look (hi (look q j)) k)) := by
    simp [Edges,captureGate,t2,t3,t4,t5,t6]
  constructor
  · rintro ⟨g,ed,t⟩
    obtain ⟨j,k,jq,kl,rfl⟩ := (hz g).mp ed
    have e := (gate_bit_read _ _ _ _ _ _ _).mp t
    rw [opposite_stable] at e
    exact ⟨j,k,jq,kl,e⟩
  · rintro ⟨j,k,jq,kl,e⟩
    exact ⟨_,(hz _).mpr ⟨j,k,jq,kl,rfl⟩,(gate_bit_read _ _ _ _ _ _ _).mpr
      ((opposite_stable _).symm ▸ e)⟩

theorem witness_children_exact (P z X Q : M.obj) (i v : N M) :
    (∃ g : N M, Edges Q (noWitness i v) g ∧ Truth P z X Q g) ↔
      ∃ q : N M, M.mem (cp i q).v (witnessBank (tailDomain M) Q) ∧ NumCaptures P z X q v := by
  have hz (g : N M) :
      Edges Q (noWitness i v) g ↔
        ∃ q : N M, M.mem (cp i q).v (witnessBank (tailDomain M) Q) ∧ g = captureGate v q := by
    simp [Edges,noWitness,t2,t3,t4,t5,t6]
  constructor
  · rintro ⟨g,ed,t⟩
    obtain ⟨q,e,rfl⟩ := (hz g).mp ed
    exact ⟨q,e,(gate_capture_read _ _ _ _ _ _).mp t⟩
  · rintro ⟨q,e,h⟩
    exact ⟨_,(hz _).mpr ⟨q,e,rfl⟩,(gate_capture_read _ _ _ _ _ _).mpr h⟩

theorem cover_children_exact (P z X Q : M.obj) (i v : N M) :
    (∃ g : N M, Edges Q (noCover i v) g ∧ Truth P z X Q g) ↔
      ∃ k : N M, isSlot v k ∧ outputAt P z X i = outputAt P z X (selection v k) := by
  have hz (g : N M) :
      Edges Q (noCover i v) g ↔ ∃ k : N M, isSlot v k ∧ g = eqGate i (selection v k) := by
    simp [Edges,noCover,t2,t3,t4,t5,t6]
  constructor
  · rintro ⟨g,ed,t⟩
    obtain ⟨k,e,rfl⟩ := (hz g).mp ed
    exact ⟨k,e,(gate_eq_read _ _ _ _ _ _).mp t⟩
  · rintro ⟨k,e,h⟩
    exact ⟨_,(hz _).mpr ⟨k,e,rfl⟩,(gate_eq_read _ _ _ _ _ _).mpr h⟩

theorem neg_children_exact (P z X Q : M.obj) (i v : N M) :
    (∃ g : N M, Edges Q (neqGate i v) g ∧ Truth P z X Q g) ↔
      outputAt P z X i = outputAt P z X v := by
  have hz (g : N M) : Edges Q (neqGate i v) g ↔ g = eqGate i v := by
    simp [Edges,neqGate,t2,t3,t4,t5,t6]
  constructor
  · rintro ⟨g,ed,t⟩
    rw [(hz g).mp ed] at t
    exact (gate_eq_read _ _ _ _ _ _).mp t
  · intro h
    exact ⟨_,(hz _).mpr rfl,(gate_eq_read _ _ _ _ _ _).mpr h⟩

def InputHit (P : RawPlan M) (z P₀ R x : M.obj) (g : N M) :=
  ∃ b : N M, Inputs P z P₀ g b ∧ IU4102.row R b.v x

def ChildHit (P₀ z x Q : M.obj) (g : N M) :=
  ∃ c : N M, Edges Q g c ∧ Truth P₀ z x Q c

theorem eq_input_hit (P : RawPlan M) {C R z x P₀ K : M.obj} (basis : Refined P C R)
    (za : M.mem z P.a) (zv : IU4102.void z) (hx : M.mem x P.X)
    (raw : IU311Internal.Raw M P₀ K) (i j : N M) :
    InputHit P z P₀ R x (eqGate i j) ↔ outputAt P₀ z x i ≠ outputAt P₀ z x j := by
  have h (b : N M) : Inputs P z P₀ (eqGate i j) b ↔ InlinePayloadViolation P z (cp i j) b := by
    simp [Inputs,eqGate,t2,t3,t4,t5,t6,nz.symm]
  unfold InputHit
  exact (exists_congr fun _ => and_congr_left' (h _)).trans (actual_payload_mismatch P basis za zv hx raw i j)

theorem bit_input_hit (P : RawPlan M) {C R z x P₀ K : M.obj} (basis : Refined P C R)
    (za : M.mem z P.a) (zv : IU4102.void z) (hx : M.mem x P.X)
    (raw : IU311Internal.Raw M P₀ K) (i n b : N M) :
    InputHit P z P₀ R x (bitGate i n b) ↔ bit (view M (outputAt P₀ z x i)) n = opposite b := by
  have h (c : N M) : Inputs P z P₀ (bitGate i n b) c ↔ wrongPoolPrefix P z P₀ (cp i (cp n b)) c := by
    simp [Inputs,bitGate,t2,t3,t4,t5,t6]
  unfold InputHit
  exact (exists_congr fun _ => and_congr_left' (h _)).trans
    (actual_wrong_pool_prefix P basis za zv hx raw i n b)

theorem static_hit (P : RawPlan M) {C R z x P₀ : M.obj} (basis : Refined P C R)
    (hx : M.mem x P.X) (i w v : N M) :
    InputHit P z P₀ R x (stageGate i w v) ↔ ¬ StaticOK i w v := by
  have h (b : N M) : Inputs P z P₀ (stageGate i w v) b ↔ b = topWord M ∧ ¬ StaticOK i w v := by
    simp [Inputs,stageGate,t2,t3,t4,t5,t6]
  constructor
  · rintro ⟨b,i,r⟩
    exact (h b |>.mp i).2
  · intro s
    exact ⟨_,(h _).mpr ⟨rfl,s⟩,(top_word_rows P basis x).mpr hx⟩

theorem capture_hit (P : RawPlan M) {C R z x P₀ : M.obj} (basis : Refined P C R)
    (hx : M.mem x P.X) (v q : N M) :
    InputHit P z P₀ R x (captureGate v q) ↔ ¬ CapturesSlots v q := by
  have h (b : N M) : Inputs P z P₀ (captureGate v q) b ↔ b = topWord M ∧ ¬ CapturesSlots v q := by
    simp [Inputs,captureGate,t2,t3,t4,t5,t6]
  constructor
  · rintro ⟨b,i,r⟩
    exact (h b |>.mp i).2
  · intro s
    exact ⟨_,(h _).mpr ⟨rfl,s⟩,(top_word_rows P basis x).mpr hx⟩

theorem read_semantics (P : RawPlan M) {C R z x P₀ K : M.obj} (basis : Refined P C R)
    (za : M.mem z P.a) (zv : IU4102.void z) (hx : M.mem x P.X)
    (raw : IU311Internal.Raw M P₀ K) (Q : M.obj) (g : N M) :
    Truth P₀ z x Q g ↔ ¬ InputHit P z P₀ R x g ∧ ¬ ChildHit P₀ z x Q g := by
  by_cases h0 : lo g = 0
  · have eq : eqGate (lo (hi g)) (hi (hi g)) = g := by
      unfold eqGate
      rw [pair_split,← h0,pair_split]
    rw [←eq,gate_eq_read,eq_input_hit P basis za zv hx raw]
    have no : ¬ ChildHit P₀ z x Q (eqGate (lo (hi g)) (hi (hi g))) := by
      rintro ⟨c,e,_⟩
      have d := edges_down e
      rw [eqGate,lo_cp] at d
      exact lt0 _ d
    rw [and_iff_left no]
    exact ⟨fun a h => h a,Classical.byContradiction⟩
  by_cases h1 : lo g = 1
  · have eq : bitGate (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g))) = g := by
      unfold bitGate
      rw [pair_split,pair_split,← h1,pair_split]
    rw [←eq,gate_bit_read,bit_input_hit P basis za zv hx raw]
    have no : ¬ ChildHit P₀ z x Q (bitGate (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g)))) := by
      rintro ⟨c,e,_⟩
      unfold Edges bitGate at e
      simp [t2,t3,t4,t5,t6] at e
    rw [and_iff_left no]
    exact (not_opposite_bit _ _ _).symm
  by_cases h2 : lo g = t2 M
  · have eq : neqGate (lo (hi g)) (hi (hi g)) = g := by
      unfold neqGate
      rw [pair_split,← h2,pair_split]
    rw [←eq,gate_neq_read,ChildHit,neg_children_exact]
    have no : ¬ InputHit P z P₀ R x (neqGate (lo (hi g)) (hi (hi g))) := by
      rintro ⟨b,e,_⟩
      unfold Inputs neqGate at e
      simp [t2,t3,t4,t5,t6] at e
    rw [and_iff_right no]
  by_cases h3 : lo g = t3 M
  · have eq : noCover (lo (hi g)) (hi (hi g)) = g := by
      unfold noCover
      rw [pair_split,← h3,pair_split]
    rw [←eq,gate_cover_read,ChildHit,cover_children_exact]
    have no : ¬ InputHit P z P₀ R x (noCover (lo (hi g)) (hi (hi g))) := by
      rintro ⟨b,e,_⟩
      unfold Inputs noCover at e
      simp [t2,t3,t4,t5,t6] at e
    rw [and_iff_right no]
  by_cases h4 : lo g = t4 M
  · have eq : captureGate (lo (hi g)) (hi (hi g)) = g := by
      unfold captureGate
      rw [pair_split,← h4,pair_split]
    rw [←eq,gate_capture_read,ChildHit,capture_children_exact,capture_hit P basis hx,capture_split]
    exact and_congr ⟨fun h e => e h,Classical.byContradiction⟩ Iff.rfl
  by_cases h5 : lo g = t5 M
  · have eq : noWitness (lo (hi g)) (hi (hi g)) = g := by
      unfold noWitness
      rw [pair_split,← h5,pair_split]
    rw [←eq,gate_witness_read,ChildHit,witness_children_exact]
    have no : ¬ InputHit P z P₀ R x (noWitness (lo (hi g)) (hi (hi g))) := by
      rintro ⟨b,e,_⟩
      unfold Inputs noWitness at e
      simp [t2,t3,t4,t5,t6] at e
    rw [and_iff_right no]
  by_cases h6 : lo g = t6 M
  · have eq : stageGate (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g))) = g := by
      unfold stageGate
      rw [pair_split,pair_split,← h6,pair_split]
    rw [←eq,gate_stage_read,ChildHit,stage_children_exact,static_hit P basis hx,numeric_stage_split]
    exact and_congr ⟨fun h e => e h,Classical.byContradiction⟩ Iff.rfl
  · have ni : ¬ InputHit P z P₀ R x g := by
      rintro ⟨b,e,_⟩
      simp [Inputs,h0,h1,h4,h6] at e
    have nc : ¬ ChildHit P₀ z x Q g := by
      rintro ⟨b,e,_⟩
      simp [Edges,h2,h3,h4,h5,h6] at e
    simp [Truth,h0,h1,h2,h3,h4,h5,h6,ni,nc]

/-- Genuine signed-basis Borel evaluation for the whole finite stage
    predicate, with one immutable pair of input/edge matrices. -/
theorem actual_finite_stage_circuit (P : RawPlan M) {C R z P₀ K : M.obj}
    (basis : Refined P C R) (za : M.mem z P.a) (zv : IU4102.void z)
    (raw : IU311Internal.Raw M P₀ K) (Q : M.obj) :
    ∃ E L, IU4101.Matrix M.omega E ∧ IU4101.Matrix M.omega L ∧ IU4101.Founded M.omega E ∧
      ∀ x, M.mem x P.X → ∃ t, IU4101.Eval M.omega R E L x t ∧
        ∀ i w v : N M, M.mem (stageGate i w v).v t ↔ WitnessedStage P₀ z x Q i w v := by
  obtain ⟨E,me,ee⟩ := IU4101Dictionary.actual_matrix (Edges Q) (edges_code Q)
  obtain ⟨L,ml,el⟩ := IU4101Dictionary.actual_matrix (Inputs P z P₀) (inputs_code P z P₀)
  refine ⟨E,L,me,ml,actual_foundation ee,fun x hx => ?_⟩
  let pred (i : M.obj) := Truth P₀ z x Q (asN M i)
  obtain ⟨t,tt⟩ := sep M.omega
    (truth_code (V.const P₀) (V.const z) (V.const x) (V.const Q) (Num.norm (V.root M))
      (fun _ => ⟨K,raw⟩))
  have tr (i : N M) : M.mem i.v t ↔ Truth P₀ z x Q i := by
    rw [tt,and_iff_right i.ok,asN_v]
  refine ⟨t,⟨fun i hi => ((tt _).mp hi).1,fun n no => ?_⟩,fun i w v =>
    (tr _).trans ((gate_stage_read _ _ _ _ _ _ _).trans (witnessed_stage_iff_numeric raw _ _ _).symm)⟩
  let i : N M := ⟨n,no⟩
  have il : (∃ j, IU4102.val L n j ∧ IU4102.row R j x) ↔ InputHit P z P₀ R x i := by
    constructor
    · rintro ⟨j,l,h⟩
      let b : N M := ⟨j,(IU4101.matrixType ml l).2⟩
      exact ⟨b,(el i b).mp l,h⟩
    · rintro ⟨j,b,h⟩
      exact ⟨j.v,(el i j).mpr b,h⟩
  have ec : (∃ j, IU4102.val E n j ∧ M.mem j t) ↔ ChildHit P₀ z x Q i := by
    constructor
    · rintro ⟨j,v,h⟩
      let b : N M := ⟨j,(IU4101.matrixType me v).2⟩
      exact ⟨b,(ee i b).mp v,(tr b).mp h⟩
    · rintro ⟨j,v,h⟩
      exact ⟨j.v,(ee i j).mpr v,(tr j).mpr h⟩
  change M.mem i.v t ↔ _
  exact (tr i).trans ((read_semantics P basis za zv hx raw Q i).trans
    (and_congr (not_congr il.symm) (not_congr ec.symm)))

end IU4101StageCircuit
