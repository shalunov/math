import IU4101OutputBitCircuit
import IU4101BasisTransport

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101BottomBoard IU4101BottomWords IU4101BottomRecords IU4101BottomFiniteCode
open IU4101BottomExtension IU4101BottomCoverage IU4101AnchoredBoard IU4101NumericStages
open IU4101WitnessedExtension IU4101LeastCircuit IU4101OutputBitCircuit Classical
noncomputable section
namespace IU4101SelectedTail
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 14000000
set_option maxRecDepth 9000
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def actualValue (P z X Q i : M.obj) := outputAt P z X (chosenRecord P z X Q (pred (asN M i)))

def actualSelectedTail (P z X Q : M.obj) := IU311Internal.tab M (tailDomain M) (actualValue P z X Q)

theorem actual_value_code {P z X Q i : Γ → M.obj} (dP : V A P) (dz : V A z) (dX : V A X)
    (dQ : V A Q) (di : V A i) : V A (fun t => actualValue (P t) (z t) (X t) (Q t) (i t)) := by
  let k := (Num.norm di).pred.s
  exact output_at_code dP dz dX (IU4101StageCircuit.selection_code ((witnessed_plan_code dP dz dX dQ).call k) k)

theorem selected_tail_code {P z X Q : Γ → M.obj} (dP : V A P) (dz : V A z) (dX : V A X)
    (dQ : V A Q) : V A (fun t => actualSelectedTail (P t) (z t) (X t) (Q t)) :=
  IU311Internal.vTab (V.const _) (actual_value_code dP.up dz.up dX.up dQ.up (V.last A))

theorem selected_tail_spec (P z X Q : M.obj) :
    IU311Internal.On M (tailDomain M) (actualSelectedTail P z X Q) ∧
      ∀ i, M.mem i (tailDomain M) → read M (actualSelectedTail P z X Q) i = actualValue P z X Q i :=
  IU311Internal.tab_spec _ (actual_value_code (V.const P) (V.const z) (V.const X) (V.const Q) (V.root M))

theorem selected_tail_reads (P z X Q : M.obj) (k : N M) :
    read M (actualSelectedTail P z X Q) (S k).v = outputAt P z X (chosenRecord P z X Q k) := by
  rw [(selected_tail_spec P z X Q).2 _ (positive_slot _)]
  rw [actualValue,asN_v]
  simp

theorem selected_plan_mono {P K z X Q : M.obj} (raw : IU311Internal.Raw M P K)
    (tests : IU311Internal.Tests M (tailDomain M) M.empty Q)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q P) {i j : N M} (ij : i ≤ j) :
    M.sub (slotSet (witnessedPlan P z X Q i)) (slotSet (witnessedPlan P z X Q j)) ∧
      M.sub (markOf P z X (witnessedPlan P z X Q i)) (markOf P z X (witnessedPlan P z X Q j)) := by
  have act (n : N M) := (witnessed_plan_actual (z:=z) (X:=X) raw tests good).2 n
  let f := witnessedPlan P z X Q
  apply D.ind (r:=fun j => i ≤ j → M.sub (slotSet (f i)) (slotSet (f j)) ∧
    M.sub (markOf P z X (f i)) (markOf P z X (f j))) _ _ _ j ij
  · let q := Num.norm (V.root M)
    let t := (FnV.fixed (witnessed_plan_inside P z X Q)).call q
    exact ((Num.const i).le q).imp ((IU311Internal.dSub (V.const _) (slot_set_code t)).and
      (IU311Internal.dSub (V.const _) (mark_of_code (V.const P) (V.const z) (V.const X) t)))
  · rintro (rfl|l)
    · exact ⟨fun _ p => p,fun _ p => p⟩
    · exact (lt0 _ l).elim
  · intro n ih il
    rcases il with rfl|l
    · exact ⟨fun _ p => p,fun _ p => p⟩
    · have u := ih (ltS.mp l)
      exact ⟨fun a h => (act n).1.2.1 _ (u.1 a h),fun x h => (act n).1.2.2.1 _ (u.2 x h)⟩

theorem actual_selected_tail_good {P K z X Q : M.obj} (raw : IU311Internal.Raw M P K)
    (tests : IU311Internal.Tests M (tailDomain M) M.empty Q)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q P) :
    let B := actualSelectedTail P z X Q
    IU311Internal.ArrayOn M (tailDomain M) B ∧
      IU311Internal.Injects M (tailDomain M) B ∧ IU311Internal.Pass M Q B ∧
      ∀ r, M.mem r (IU311Internal.Values M B) ↔ PrintedRecord P z X r := by
  let B := actualSelectedTail P z X Q
  let f := witnessedPlan P z X Q
  let G := markOf P z X
  have a := selected_tail_spec P z X Q
  obtain ⟨legal,s⟩ := witnessed_plan_actual (z:=z) (X:=X) raw tests good
  have stage (n : N M) := witnessed_stage_to_stage (s n).1
  have mono (i j : N M) (ij : i ≤ j) :
      M.sub (slotSet (f i)) (slotSet (f j)) ∧ M.sub (G (f i)) (G (f j)) :=
    selected_plan_mono raw tests good ij
  have rd (k : N M) :
      read M B (S k).v = read M (G (f (S k))) (S k).v := by
    rw [selected_tail_reads]
    exact (read_slot P z X (slot_mem.mp (stage k).2.2.2.1)).symm
  have atMax (k l : N M) : ∃ m, k ≤ m ∧ l ≤ m := by
    rcases total k l with h|h
    · exact ⟨l,h,refl _⟩
    · exact ⟨k,refl _,le_of_lt h⟩
  have sync (j : N M) (i : M.obj) (hin : M.mem i (slotSet (f j))) :
      read M B i = read M (G (f j)) i := by
    obtain ⟨k,rfl⟩ := positive_cases ((legal j).sub _ hin)
    have kcover := (stage k).2.2.2.1
    obtain ⟨m,jm,km⟩ := atMax j (S k)
    have r₁ := covers_old_slot (mono j m jm).1 (mono j m jm).2 (legal j).array (legal m).array hin
    have r₂ := covers_old_slot (mono (S k) m km).1 (mono (S k) m km).2
      (legal (S k)).array (legal m).array kcover
    exact (rd k).trans (r₂.2.symm.trans r₁.2)
  have arr : IU311Internal.ArrayOn M (tailDomain M) B := by
    refine ⟨a.1,fun i hi => ?_⟩
    obtain ⟨k,rfl⟩ := positive_cases hi
    rw [rd k]
    exact (legal (S k)).array.2 _ (stage k).2.2.2.1
  have all (j : N M) : M.sub (G (f j)) B := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := ((legal j).array.1 _).mp hp
    exact (arr.1 _).mpr ⟨i,(legal j).sub _ hi,congrArg (M.ordered i) (sync j i hi).symm⟩
  refine ⟨arr,?_,fun j => (stage j).2.2.2.2.2 _ ⟨arr,all (S j)⟩,fun r => ?_⟩
  · intro i j hi hj e
    obtain ⟨k,rfl⟩ := positive_cases hi
    obtain ⟨l,rfl⟩ := positive_cases hj
    obtain ⟨m,km,lm⟩ := atMax (S k) (S l)
    have ik := (mono (S k) m km).1 _ (stage k).2.2.2.1
    have il := (mono (S l) m lm).1 _ (stage l).2.2.2.1
    rw [sync m _ ik,sync m _ il] at e
    exact (legal m).inj _ _ ik il e
  · constructor
    · intro h
      obtain ⟨_,i,mem⟩ := (IU311Internal.mem_values _ _).mp h
      obtain ⟨j,hj,e⟩ := (arr.1 _).mp mem
      obtain rfl := (op_inj e).1
      obtain ⟨k,rfl⟩ := positive_cases hj
      have eq := (op_inj e).2
      rw [rd k] at eq
      exact eq.symm ▸ (legal (S k)).names _ (stage k).2.2.2.1
    · intro h
      have he := printed_index_exact h
      exact he.symm ▸ covers_old_value (all (S (printedIndex P z X r)))
        (stage (printedIndex P z X r)).2.2.2.2.1

open IU4102.Native

def witnessedImage (P : RawPlan M) (z c pools Q : M.obj) (r : Real M) (x : M.obj) :=
  physicalBoard P.a z c (attachZero pools r (actualSelectedTail (IU311Internal.laterPools M pools) z x Q))

theorem witnessed_image_code (P : RawPlan M) {z c pools Q x : Γ → M.obj} {r : Γ → Real M}
    (dz : V A z) (dc : V A c) (dpools : V A pools) (dQ : V A Q) (dx : V A x) (dr : RV A r) :
    V A (fun t => witnessedImage P (z t) (c t) (pools t) (Q t) (r t) (x t)) := by
  have p : V A (fun t => IU311Internal.laterPools M (pools t)) := by
    unfold IU311Internal.laterPools
    exact IU311Internal.vTab (V.const _)
      (dpools.up.rd (Num.norm (V.last A)).s.v)
  exact physical_board_code (V.const P.a) dz dc
    (attach_zero_code dpools (selected_tail_code p dz dx dQ) dr)

theorem witnessed_image_patch (P : RawPlan M) (z c pools Q : M.obj) (r : Real M) (x : M.obj)
    (arr : IU311Internal.ArrayOn M (tailDomain M)
      (actualSelectedTail (IU311Internal.laterPools M pools) z x Q)) :
    witnessedImage P z c pools Q r x =
      patch P.a z (backRead c (anchor pools r).v)
        (bottomRoster (attachZero pools r (actualSelectedTail (IU311Internal.laterPools M pools) z x Q))) := by
  unfold witnessedImage physicalBoard
  rw [(attach_spec (P:=pools) r arr).2.1]

theorem arbitrary_coord_code (P : RawPlan M) {j : Γ → N M} {i k n m : Γ → M.obj}
    (dj : Num A j) (di : V A i) (dk : V A k) (dn : V A n) (dm : V A m) :
    D A (fun x => readCoord P (j x).v (i x) (k x) (n x) (m x)) := by
  let s := fun t => match t with
    | 6 => fun x => (j x).v
    | 7 => i
    | 8 => k
    | 9 => n
    | 10 => m
    | 0 => fun _ => P.J
    | 1 => fun _ => P.S
    | 2 => fun _ => P.z
    | 3 => fun _ => P.u
    | 4 => fun _ => P.v
    | _ => fun _ => P.t
  have h (t : Nat) : V A (s t) := by
    rcases t with _|_|_|_|_|_|_|_|_|_|_|t <;> first | exact dj.v | exact di | exact dk | exact dn | exact dm | exact V.const _
  exact (IU4101RawCoordinates.of_formula (coordinateReadF 0 1 2 3 4 5 6 7 8 9 10) h).congr
    (fun x => coordinateReadS (fun t => s t x) 0 1 2 3 4 5 6 7 8 9 10)

theorem raw_test_code {x i k n m : Γ → M.obj}
    (dx : V A x) (di : V A i) (dk : V A k) (dn : V A n) (dm : V A m) :
    D A (fun a => RawTest (x a) (i a) (k a) (n a) (m a)) := by
  let f := fun v => match v with
    | 0 => x
    | 1 => i
    | 2 => k
    | 3 => n
    | _ => m
  have u (v : Nat) : V A (f v) := by rcases v with _|_|_|_|v <;> assumption
  exact (IU4101RawCoordinates.of_formula (rawTestF 0 1 2 3 4) u).congr
    (fun x => rawTestS (fun i => f i x) 0 1 2 3 4)

def HasCoordinate (P : RawPlan M) (j : N M) := ∃ i k n m, readCoord P j.v i k n m

def constantOutput (P : RawPlan M) (z ref : M.obj) (j : N M) :=
  ¬ HasCoordinate P j ∨ ∃ i k n m, i ≠ z ∧ readCoord P j.v i k n m ∧ RawTest ref i k n m

theorem has_coordinate_code (P : RawPlan M) {j : Γ → N M} (dj : Num A j) :
    D A (fun t => HasCoordinate P (j t)) := by
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  exact arbitrary_coord_code P dj.up.up.up.up (V.last A).up.up.up (V.last A.up).up.up
    (V.last A.up.up).up (V.last A.up.up.up)

theorem constant_output_code (P : RawPlan M) {z ref : Γ → M.obj} {j : Γ → N M}
    (dz : V A z) (dref : V A ref) (dj : Num A j) :
    D A (fun t => constantOutput P (z t) (ref t) (j t)) := by
  apply D.or (has_coordinate_code P dj).neg
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  let i := (V.last A).up.up.up
  let k := (V.last A.up).up.up
  let n := (V.last A.up.up).up
  let m := V.last A.up.up.up
  exact (i.eq dz.up.up.up.up).neg.and
    ((arbitrary_coord_code P dj.up.up.up.up i k n m).and
      (raw_test_code dref.up.up.up.up i k n m))

def trueGate (M : Model.{u}) := cp (IU4101StageCircuit.t5 M) 0

def outputRows (P : RawPlan M) (z ref : M.obj) (j gate : N M) :=
  (gate = trueGate M ∧ constantOutput P z ref j) ∨
    ∃ k n b : N M, readCoord P j.v z k.v n.v (IU823FO.bool b).v ∧
      gate = IU4101LeastCircuit.oldGate (outputBit k n b)

theorem output_rows_code (P : RawPlan M) (z ref : M.obj) {j g : Γ → N M}
    (dj : Num A j) (dg : Num A g) :
    D A (fun t => outputRows P z ref (j t) (g t)) := by
  apply D.or ((dg.eq (Num.const _)).and (constant_output_code P (V.const z) (V.const ref) dj))
  apply D.exN
  apply D.exN
  apply D.exN
  let k := (Num.norm (V.last A)).up.up
  let n := (Num.norm (V.last A.up)).up
  let b := Num.norm (V.last A.up.up)
  exact (zero_coord_code P z dj.up.up.up k n b.bool).and
    (dg.up.up.up.eq ((Num.const 0).cp
      ((Num.const _).cp (k.cp (n.cp b)))))

theorem bottom_raw_typed (P : RawPlan M) {x z k n m : M.obj} (zv : IU4102.void z)
    (hx : M.mem x P.X) (test : RawTest x z k n m) :
    M.mem k M.omega ∧ M.mem n M.omega ∧ M.mem m M.omega := by
  let r := (P.raw _).mp hx
  have test' := test
  obtain ⟨U,u,vu,kv,_⟩ := test'
  have g := r.base z U vu zv
  have kIn := IU4103.typed g kv
  have nm := (rawTestDigit r vu g kv (.inl zv)).mp test
  have out := IU4103.typed kIn.2 nm
  exact ⟨kIn.1,out.1,bitsInsideOmega P.H P.hw out.2⟩

theorem uses_boolean (P : RawPlan M) {z base : M.obj} (za : M.mem z P.a) (zv : IU4102.void z)
    (br : RawAddressData M.omega P.a base)
    {B : M.obj} (k n m : N M) :
    RawTest (patch P.a z base (bottomRoster B)) z k.v n.v m.v →
      IU823FO.bool m = m := by
  intro h
  have b := N.ext ((patched_bottom_test P.H za zv br B k n m.v).mp h)
  rw [b,bit_bool]


theorem physical_other_read (P : RawPlan M) {z base i k n m F : M.obj}
    (ne : i ≠ z) (br : RawAddressData M.omega P.a base) (fr : ZeroRoster M F)
    (zv : IU4102.void z) :
    RawTest (patch P.a z base F) i k n m ↔ RawTest base i k n m := by
  by_cases h : M.mem i P.a
  · exact patch_other_test h ne br
  · have B := patch_raw P.H zv br fr
    exact ⟨fun ⟨_,_,v,_⟩ => (h (IU4103.typed B.family v).1).elim,
      fun ⟨_,_,v,_⟩ => (h (IU4103.typed br.family v).1).elim⟩

theorem physical_output_rows (P : RawPlan M) {z c pools Q x : M.obj} {r : Real M}
    (za : M.mem z P.a) (zv : IU4102.void z)
    (baseRaw : RawAddressData M.omega P.a (backRead c (anchor pools r).v))
    (arr : IU311Internal.ArrayOn M (tailDomain M)
      (actualSelectedTail (IU311Internal.laterPools M pools) z x Q))
    (hy : M.mem (witnessedImage P z c pools Q r x) P.X)
    (T : M.obj)
    (trueNode : M.mem (trueGate M).v T)
    (out : ∀ k n b : N M, M.mem (IU4101LeastCircuit.oldGate (outputBit k n b)).v T ↔
      payloadObservation (IU311Internal.laterPools M pools) z x
        (chosenRecord (IU311Internal.laterPools M pools) z x Q k) n b)
    (j : N M) :
    IU4102.row P.O j.v (witnessedImage P z c pools Q r x) ↔
      ∃ g : N M, outputRows P z (backRead c (anchor pools r).v) j g ∧ M.mem g.v T := by
  let tail := actualSelectedTail (IU311Internal.laterPools M pools) z x Q
  let board := attachZero pools r tail
  let D := backRead c (anchor pools r).v
  let y := witnessedImage P z c pools Q r x
  have phys : y = patch P.a z D (bottomRoster board) := witnessed_image_patch P z c pools Q r x arr
  have fr : ZeroRoster M (bottomRoster board) := (bottom_roster_actual board).1
  have att := attach_spec (P:=pools) r arr
  have bit_read (k n b : N M) :
      RawTest y z k.v n.v (IU823FO.bool b).v ↔
        payloadObservation (IU311Internal.laterPools M pools) z x
          (chosenRecord (IU311Internal.laterPools M pools) z x Q k) n b := by
    rw [phys,patched_bottom_test P.H za zv baseRaw ] 
    unfold payloadObservation
    rw [att.2.2 _ (positive_slot k),selected_tail_reads]
    exact ⟨fun e => (N.ext e).symm,fun e => congrArg N.v e.symm⟩
  constructor
  · intro row
    by_cases blank : HasCoordinate P j
    · obtain ⟨i,k,n,m,c⟩ := blank
      have h := ((oldRow_test P c y).mp row).2
      by_cases e : i = z
      · subst i
        obtain ⟨kn,nn,mn⟩ := bottom_raw_typed P zv hy h
        let k' : N M := ⟨k,kn⟩
        let n' : N M := ⟨n,nn⟩
        let b' : N M := ⟨m,mn⟩
        have bm : IU823FO.bool b' = b' := by
          apply uses_boolean P za zv baseRaw (B:=board) k' n'
          exact phys ▸ h
        have coord : readCoord P j.v z k'.v n'.v (IU823FO.bool b').v := by rwa [bm]
        have raw : RawTest y z k'.v n'.v (IU823FO.bool b').v := by rwa [bm]
        exact ⟨_,.inr ⟨k',n',b',coord,rfl⟩,(out _ _ _).mpr ((bit_read _ _ _).mp raw)⟩
      · exact ⟨trueGate M,.inl ⟨rfl,.inr ⟨i,k,n,m,e,c,
          (physical_other_read P e baseRaw fr zv).mp (phys ▸ h)⟩⟩,trueNode⟩
    · exact ⟨trueGate M,.inl ⟨rfl,.inl blank⟩,trueNode⟩
  · rintro ⟨g,⟨_,blank|⟨i,k,n,m,e,c,h⟩⟩|⟨k,n,b,c,rfl⟩,mem⟩
    · exact (oldRow_blank P j blank y).mpr hy
    · exact (oldRow_test P c y).mpr ⟨hy,phys.symm ▸
        (physical_other_read P e baseRaw fr zv).mpr h⟩
    · exact (oldRow_test P c y).mpr ⟨hy,(bit_read k n b).mpr ((out _ _ _).mp mem)⟩



theorem retag_bottom_output (P : RawPlan M) {C R : M.obj} (basis : Refined P C R)
    {E L : M.obj} (me : IU4101.Matrix M.omega E) (ml : IU4101.Matrix M.omega L)
    (wf : IU4101.Founded M.omega E) :
    ∃ E' L', IU4101.Matrix M.omega E' ∧ IU4101.Matrix M.omega L' ∧ IU4101.Founded M.omega E' ∧
      ∀ x, M.mem x P.X → ∀ t, IU4101.Eval M.omega R E L x t →
        ∃ v, IU4101.Eval M.omega R E' L' x v ∧ M.mem (trueGate M).v v ∧
          ∀ i : N M, M.mem (IU4101LeastCircuit.oldGate i).v v ↔ M.mem i.v t := by
  obtain ⟨E',mE,eE⟩ := IU4101Dictionary.actual_matrix (IU4101LeastCircuit.LiftEdges E)
    (IU4101LeastCircuit.lift_edges_code E)
  obtain ⟨L',mL,eL⟩ := IU4101Dictionary.actual_matrix (IU4101LeastCircuit.LiftInputs L)
    (IU4101LeastCircuit.lift_inputs_code L)
  refine ⟨E',L',mE,mL,IU4101LeastCircuit.lift_foundation wf eE mE,fun x hx t ht => ?_⟩
  obtain ⟨v,vv⟩ := sep M.omega
    (IU4101LeastCircuit.lift_truth_code (V.const t) (Num.norm (V.root M)))
  have rd (i : N M) : M.mem i.v v ↔ IU4101LeastCircuit.LiftTruth t i := by
    rw [vv,and_iff_right i.ok,asN_v]
  have true (s : IU4101LeastCircuit.LiftTruth t (trueGate M)) : M.mem (trueGate M).v v := (rd _).mpr s
  refine ⟨v,⟨fun j h => ((vv _).mp h).1,fun j jw => ?_⟩,true ?_,
    fun i => (rd _).trans (IU4101LeastCircuit.old_read t i)⟩
  · let i : N M := ⟨j,jw⟩
    have test : (∃ k, IU4102.val L' j k ∧ IU4102.row R k x) ↔
        IU4101LeastCircuit.TestHit L R x i := by
      constructor
      · rintro ⟨k,l,h⟩
        let a : N M := ⟨k,(IU4101.matrixType mL l).2⟩
        exact ⟨a,(eL i a).mp l,h⟩
      · rintro ⟨a,l,h⟩
        exact ⟨a.v,(eL i a).mpr l,h⟩
    have edge : (∃ k, IU4102.val E' j k ∧ M.mem k v) ↔ IU4101LeastCircuit.EdgeHit E t i := by
      constructor
      · rintro ⟨k,l,h⟩
        let a : N M := ⟨k,(IU4101.matrixType mE l).2⟩
        exact ⟨a,(eE i a).mp l,(rd a).mp h⟩
      · rintro ⟨a,l,h⟩
        exact ⟨a.v,(eE i a).mpr l,(rd a).mpr h⟩
    change M.mem i.v v ↔ _
    exact (rd i).trans ((IU4101LeastCircuit.lift_semantics P basis hx me ml ht i).trans
      (and_congr (not_congr test.symm) (not_congr edge.symm)))
  · let n := IU4101StageCircuit.t5 M
    have ⟨a,b,c,d,e,_⟩ := IU4101StageCircuit.tag_seq M
    have h04 := IU823FO.trans (IU823FO.trans (IU823FO.trans a b) c) d
    have h05 := IU823FO.trans h04 e
    have h15 := IU823FO.trans (IU823FO.trans (IU823FO.trans b c) d) e
    have h25 := IU823FO.trans (IU823FO.trans c d) e
    have h35 := IU823FO.trans d e
    unfold IU4101LeastCircuit.LiftTruth trueGate
    simp only [lo_cp,hi_cp]
    exact ⟨fun u => (ne_of_lt h05 u.symm).elim,fun u => (ne_of_lt h15 u.symm).elim,
      fun u => (ne_of_lt h25 u.symm).elim,fun u => (ne_of_lt h35 u.symm).elim,
      fun u => (ne_of_lt e u.symm).elim⟩

/-- An actual single same-carrier bottom-record construction is Borel
    in the original signed basis and lands in an arbitrary genuine
    dense Core. The upper coordinates come from one fixed chart seed;
    this cannot yet witness RangeInto at arbitrary ranks. -/
theorem actual_borel_bottom_image_certified (P : RawPlan M) {C R z G c D : M.obj}
    (basis : Refined P C R) (za : M.mem z P.a) (zv : IU4102.void z)
    (chart : Chart P.X R G c) (dense : DenseChart G)
    (gcore : IU4101Cantor.CodedCore M G) (core : IU4101.Core M.omega P.X R D) :
    ∃ (pools Q g : M.obj) (r : Real M), IU4102.graph g (IU4102.el P.X) (IU4102.el D) ∧
      IU4101.Borel M.omega R R g ∧
      IU311Internal.Raw M (IU311Internal.laterPools M pools) (IU311Internal.firstPool M pools) ∧
      IU311Internal.Tests M (tailDomain M) M.empty Q ∧
      IU311Internal.RawGoodSections M (tailDomain M) Q (IU311Internal.laterPools M pools) ∧
      ∀ x, M.mem x P.X →
        let tail := actualSelectedTail (IU311Internal.laterPools M pools) z x Q
        IU4102.val g x (witnessedImage P z c pools Q r x) ∧
          IU311Internal.Injects M (tailDomain M) tail ∧
          (∀ q, M.mem q (IU311Internal.Values M tail) ↔ PrintedRecord (IU311Internal.laterPools M pools) z x q) := by
  obtain ⟨W,pools,K,_,raw,stage⟩ := actual_anchored_payloads P basis za zv chart dense gcore core
  let r : Real M := tape (fun _ => 0)
  obtain ⟨hi,tests,good,dock⟩ := stage r
  let Q := pinnedTests pools W r
  let tail (x : M.obj) := actualSelectedTail (IU311Internal.laterPools M pools) z x Q
  let f (x : M.obj) := witnessedImage P z c pools Q r x
  let ref := backRead c (anchor pools r).v
  have br : RawAddressData M.omega P.a ref := by
    obtain ⟨a,h⟩ := chart.onto _ hi
    have e : ref = a := pick_spec ((val_iff _ _ _).mp h)
      (fun _ v => chart.injective _ _ _ ((val_iff _ _ _).mpr v) h)
    rw [e]
    exact (P.raw _).mp (IU4103.typed chart.graph h).1
  have ok (x : M.obj) := actual_selected_tail_good (z:=z) (X:=x) raw tests good
  have memD (x : M.obj) : M.mem (f x) D :=
    (dock _ (ok x).1).mp (ok x).2.2.1
  have fc : V (base M) f := witnessed_image_code P (V.const _) (V.const _) (V.const _)
    (V.const _) (V.root M) (RV.const r)
  obtain ⟨g,hg,eg⟩ := graph_exact P.X (P:=IU4102.el D) fc (fun x _ => memD x)
  obtain ⟨E,L,me,ml,wf,evaluate⟩ := actual_selected_bottom_bits P basis za zv raw tests good
  obtain ⟨E',L',mE,mL,wf',eRetag⟩ := retag_bottom_output P basis me ml wf
  obtain ⟨M₀,mOut,eOut⟩ := IU4101Dictionary.actual_matrix (outputRows P z ref)
    (output_rows_code P z ref)
  have rawBorel : IU4101.Borel M.omega R P.O g := by
    refine ⟨E',L',M₀,mE,mL,mOut,wf',fun x y h => ?_⟩
    obtain ⟨hx,rfl⟩ := (eg x y).mp h
    have hy : M.mem (f x) P.X := core.1 _ (memD x)
    obtain ⟨t,ee,out⟩ := evaluate x hx
    obtain ⟨v,ee',tru,ret⟩ := eRetag x hx t ee
    refine ⟨v,ee',fun j jw => ?_⟩
    let k : N M := ⟨j,jw⟩
    have rdo := physical_output_rows P (pools:=pools) (Q:=Q) za zv br (ok x).1 hy v tru
      (fun k n b => (ret (outputBit k n b)).trans (out k n b)) k
    exact rdo.trans ⟨fun ⟨i,e,mem⟩ => ⟨i.v,i.ok,(eOut k i).mpr e,mem⟩,
      fun ⟨i,iw,e,mem⟩ => ⟨⟨i,iw⟩,(eOut k ⟨i,iw⟩).mp e,mem⟩⟩
  have signed : IU4101.Borel M.omega R R g := IU4101BasisTransport.borel_target_signed
    (fun x y h => core.1 y (IU4103.typed hg h).2) basis.signed_rows basis.rows rawBorel
  exact ⟨pools,Q,g,r,hg,signed,raw,tests,good,fun x hx => ⟨(eg x _).mpr ⟨hx,rfl⟩,(ok x).2.1,(ok x).2.2.2⟩⟩

theorem actual_borel_bottom_image (P : RawPlan M) {C R z G c D : M.obj}
    (basis : Refined P C R) (za : M.mem z P.a) (zv : IU4102.void z)
    (chart : Chart P.X R G c) (dense : DenseChart G)
    (gcore : IU4101Cantor.CodedCore M G) (core : IU4101.Core M.omega P.X R D) :
    ∃ (pools Q g : M.obj) (r : Real M), IU4102.graph g (IU4102.el P.X) (IU4102.el D) ∧
      IU4101.Borel M.omega R R g ∧
      ∀ x, M.mem x P.X →
        let tail := actualSelectedTail (IU311Internal.laterPools M pools) z x Q
        IU4102.val g x (witnessedImage P z c pools Q r x) ∧
          IU311Internal.Injects M (tailDomain M) tail ∧
          (∀ q, M.mem q (IU311Internal.Values M tail) ↔ PrintedRecord (IU311Internal.laterPools M pools) z x q) := by
  obtain ⟨pools,Q,g,r,hg,signed,_,_,_,h⟩ :=
    actual_borel_bottom_image_certified P basis za zv chart dense gcore core
  exact ⟨pools,Q,g,r,hg,signed,h⟩

end IU4101SelectedTail

