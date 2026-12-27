import IU4101LeastCircuit

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101BottomRecords IU4101RawNameCircuit IU4101RawPrefixCircuit IU4101NumericStages
open IU4101StageCircuit IU4101LeastCircuit IU4101DenseMixed IU4101AnchoredBoard Classical
noncomputable section
namespace IU4101OutputBitCircuit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 16000000
set_option maxRecDepth 9500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def traceRecord (k q : N M) := selection (look q (S k)) (S k)

def old (u : N M) := cp 0 u
def payloadBit (i n b : N M) := cp 1 (cp i (cp n b))
def notTrace (q : N M) := cp (t2 M) q
def contrary (k n b q : N M) := cp (t3 M) (cp k (cp n (cp b q)))
def outputBit (k n b : N M) := cp (t4 M) (cp k (cp n b))

def edges (E : M.obj) (g c : N M) :=
  let a := hi g
  let k := lo a
  let n := lo (hi a)
  let b := lo (hi (hi a))
  let q := hi (hi (hi a))
  (lo g = 0 ∧ lo c = 0 ∧ IU4102.val E a.v (hi c).v) ∨
  (lo g = t2 M ∧ c = old (traceGate a)) ∨
  (lo g = t3 M ∧ (c = notTrace q ∨ c = payloadBit (traceRecord k q) n b)) ∨
  (lo g = t4 M ∧ ∃ u : N M, S k < lo u ∧ c = contrary k n (hi (hi a)) u)

def inputs (P : RawPlan M) (z P₀ L : M.obj) (g j : N M) :=
  (lo g = 0 ∧ IU4102.val L (hi g).v j.v) ∨
  (lo g = 1 ∧ wrongPoolPrefix P z P₀ (hi g) j)

def payloadObservation (P z x : M.obj) (i n b : N M) :=
  bit (view M (outputAt P z x i)) n = IU823FO.bool b

def truth (P z x t : M.obj) (g : N M) :=
  let a := hi g
  let k := lo a
  let n := lo (hi a)
  let b := lo (hi (hi a))
  let q := hi (hi (hi a))
  (lo g = 0 → M.mem a.v t) ∧
  (lo g = 1 → payloadObservation P z x k n (hi (hi a))) ∧
  (lo g = t2 M → ¬ M.mem (traceGate a).v t) ∧
  (lo g = t3 M → M.mem (traceGate q).v t ∧ ¬ payloadObservation P z x (traceRecord k q) n b) ∧
  (lo g = t4 M → ∀ u : N M, S k < lo u →
    M.mem (traceGate u).v t → payloadObservation P z x (traceRecord k u) n (hi (hi a)))

theorem trace_record_code {k q : Γ → N M} (dk : Num A k) (dq : Num A q) :
    Num A (fun t => traceRecord (k t) (q t)) := selection_code (dq.look dk.s) dk.s

theorem edges_code (E : M.obj) {g c : Γ → N M} (dg : Num A g) (dc : Num A c) :
    D A (fun t => edges E (g t) (c t)) := by
  let a := dg.hi
  let k := a.lo
  let n := a.hi.lo
  let b := a.hi.hi.lo
  let q := a.hi.hi.hi
  apply D.or
  · exact (dg.lo.eq (Num.const 0)).and ((dc.lo.eq (Num.const 0)).and (val_code (V.const E) a dc.hi))
  apply D.or
  · exact (dg.lo.eq (Num.const _)).and (dc.eq ((Num.const 0).cp ((Num.const _).cp a)))
  apply D.or
  · exact (dg.lo.eq (Num.const _)).and ((dc.eq ((Num.const _).cp q)).or
      (dc.eq ((Num.const 1).cp ((trace_record_code k q).cp (n.cp b)))))
  apply D.and (dg.lo.eq (Num.const _))
  apply D.exN
  let u := Num.norm (V.last A)
  exact (k.s.up.lt u.lo).and (dc.up.eq ((Num.const _).cp (k.up.cp (n.up.cp (a.hi.hi.up.cp u)))))

theorem inputs_code (P : RawPlan M) (z P₀ L : M.obj) {g j : Γ → N M}
    (dg : Num A g) (dj : Num A j) :
    D A (fun t => inputs P z P₀ L (g t) (j t)) :=
  ((dg.lo.eq (Num.const 0)).and (val_code (V.const L) dg.hi dj)).or
    ((dg.lo.eq (Num.const 1)).and (wrong_pool_prefix_code P z P₀ dg.hi dj))

theorem payload_observation_code {P z x : Γ → M.obj} {i n b : Γ → N M}
    (dP : V A P) (dz : V A z) (dx : V A x) (di : Num A i) (dn : Num A n) (db : Num A b) :
    D A (fun a => payloadObservation (P a) (z a) (x a) (i a) (n a) (b a)) :=
  ((RV.view (output_at_code dP dz dx di)).bit.call dn).eq db.bool

theorem truth_code {P z x t : Γ → M.obj} {g : Γ → N M}
    (dP : V A P) (dz : V A z) (dx : V A x) (dt : V A t) (dg : Num A g) :
    D A (fun a => truth (P a) (z a) (x a) (t a) (g a)) := by
  let a := dg.hi
  let k := a.lo
  let n := a.hi.lo
  let b := a.hi.hi.lo
  let q := a.hi.hi.hi
  apply D.and ((dg.lo.eq (Num.const 0)).imp (a.v.mem dt))
  apply D.and ((dg.lo.eq (Num.const 1)).imp (payload_observation_code dP dz dx k n a.hi.hi))
  apply D.and ((dg.lo.eq (Num.const _)).imp (((Num.const _).cp a).v.mem dt).neg)
  apply D.and ((dg.lo.eq (Num.const _)).imp ((((Num.const _).cp q).v.mem dt).and
    (payload_observation_code dP dz dx (trace_record_code k q) n b).neg))
  apply D.imp (dg.lo.eq (Num.const _))
  apply D.allN
  let u := Num.norm (V.last A)
  exact (k.s.up.lt u.lo).imp ((((Num.const _).cp u).v.mem dt.up).imp
    (payload_observation_code dP.up dz.up dx.up (trace_record_code k.up u) n.up a.hi.hi.up))

theorem edge_down {E : M.obj} {g c : N M} (e : edges E g c) :
    lo c < lo g ∨ (lo g = 0 ∧ lo c = 0 ∧ IU4102.val E (hi g).v (hi c).v) := by
  obtain ⟨h01,h12,h23,h34,_,_⟩ := tag_seq M
  rcases e with r|⟨h,rfl⟩|⟨h,rfl|rfl⟩|⟨h,u,ul,rfl⟩
  · exact .inr r
  · exact .inl (by simpa only [old,lo_cp,h] using IU823FO.trans h01 h12)
  · exact .inl (by simpa only [notTrace,lo_cp,h] using h23)
  · exact .inl (by simpa only [payloadBit,lo_cp,h] using IU823FO.trans h12 h23)
  · exact .inl (by simpa only [contrary,lo_cp,h] using h34)

theorem actual_foundation {E E' : M.obj} (hE : IU4101.Founded M.omega E)
    (ee : ∀ i j : N M, IU4102.val E' i.v j.v ↔ edges E i j)
    (me : IU4101.Matrix M.omega E') : IU4101.Founded M.omega E' := by
  intro U subset nonempty
  let V₀ := IU311Internal.cut M M.omega (fun p => M.mem (old (asN M p)).v U)
  have vd (i : N M) : M.mem i.v V₀ ↔ M.mem (old i).v U := by
    unfold V₀ old
    rw [IU311Internal.mem_cut _ (((Num.const 0).cp (Num.norm (V.root M))).v.mem (V.const U)),
      and_iff_right i.ok,asN_v]
  have vsub : M.sub V₀ M.omega := fun p h => ((IU311Internal.mem_cut _
    (((Num.const 0).cp (Num.norm (V.root M))).v.mem (V.const U)) p).mp h).1
  by_cases none : IU4102.void V₀
  · let Occ (l : N M) := ∃ n : N M, lo n = l ∧ M.mem n.v U
    have code : D (base M) (fun x => Occ (asN M x)) := by
      apply D.exN
      let n := Num.norm (V.last (base M))
      exact (n.lo.eq (Num.norm (V.root M)).up).and (n.v.mem (V.const U))
    obtain ⟨x,h⟩ := Classical.not_forall.mp nonempty
    have mem : M.mem x U := Classical.byContradiction h
    let i : N M := ⟨x,subset _ mem⟩
    obtain ⟨l,⟨a,ah,au⟩,minimal⟩ := IU823FO.Machine.least (P:=Occ) code ⟨lo i,i,rfl,mem⟩
    refine ⟨a.v,au,fun j v ju => ?_⟩
    let b : N M := ⟨j,subset _ ju⟩
    rcases edge_down ((ee a b).mp v) with down|⟨a0,_,_⟩
    · exact minimal (lo b) (ah ▸ down) ⟨b,rfl,ju⟩
    · have e : old (hi a) = a := by unfold old; rw [← a0,pair_split]
      exact none _ ((vd _).mpr (e.symm ▸ au))
  · obtain ⟨a,au,min⟩ := hE V₀ vsub none
    let n : N M := ⟨a,vsub _ au⟩
    refine ⟨(old n).v,(vd n).mp au,fun j v ju => ?_⟩
    let b : N M := ⟨j,(IU4101.matrixType me v).2⟩
    rcases edge_down ((ee (old n) b).mp v) with down|⟨_,b0,l⟩
    · rw [old,lo_cp] at down
      exact lt0 _ down
    · have e : old (hi b) = b := by unfold old; rw [← b0,pair_split]
      rw [old,hi_cp] at l
      exact min _ l ((vd _).mpr (e.symm ▸ ju))

private theorem succ_eq (i j : N M) : S i = S j ↔ i = j := ⟨injS,congrArg S⟩
private theorem zero_ne_succ (i : N M) : (0 : N M) ≠ S i := (sn i).symm
private theorem one_eq_succ (i : N M) : (1 : N M) = S i ↔ i = 0 :=
  (succ_eq (0 : N M) i).trans eq_comm
private theorem succ_eq_one (i : N M) : S i = (1 : N M) ↔ i = 0 := succ_eq i 0
attribute [local simp] succ_eq zero_ne_succ one_eq_succ succ_eq_one sn nz

theorem old_read (P z x t : M.obj) (i : N M) : truth P z x t (old i) ↔ M.mem i.v t := by
  simp [truth,old,t2,t3,t4,nz.symm]

theorem payload_bit_read (P z x t : M.obj) (i n b : N M) :
    truth P z x t (payloadBit i n b) ↔ payloadObservation P z x i n b := by
  simp [truth,payloadBit,t2,t3,t4]

theorem not_trace_read (P z x t : M.obj) (q : N M) :
    truth P z x t (notTrace q) ↔ ¬ M.mem (traceGate q).v t := by
  simp [truth,notTrace,t2,t3,t4]

theorem contrary_read (P z x t : M.obj) (k n b q : N M) :
    truth P z x t (contrary k n b q) ↔
      M.mem (traceGate q).v t ∧ ¬ payloadObservation P z x (traceRecord k q) n b := by
  simp [truth,contrary,t2,t3,t4]

theorem output_bit_read (P z x t : M.obj) (k n b : N M) :
    truth P z x t (outputBit k n b) ↔
      ∀ q : N M, S k < lo q → M.mem (traceGate q).v t →
        payloadObservation P z x (traceRecord k q) n b := by
  simp [truth,outputBit,t2,t3,t4]

def TestHit (P : RawPlan M) (z P₀ L R x : M.obj) (g : N M) :=
  ∃ j : N M, inputs P z P₀ L g j ∧ IU4102.row R j.v x

def EdgeHit (E P₀ z x t : M.obj) (g : N M) :=
  ∃ c : N M, edges E g c ∧ truth P₀ z x t c

theorem old_hits (P : RawPlan M) {E L R x z P₀ t : M.obj} (me : IU4101.Matrix M.omega E)
    (ml : IU4101.Matrix M.omega L) (i : N M) :
    (TestHit P z P₀ L R x (old i) ↔ ∃ j, IU4102.val L i.v j ∧ IU4102.row R j x) ∧
    (EdgeHit E P₀ z x t (old i) ↔ ∃ j, IU4102.val E i.v j ∧ M.mem j t) := by
  have test (j : N M) : inputs P z P₀ L (old i) j ↔ IU4102.val L i.v j.v := by
    simp [inputs,old,nz.symm]
  have edge (j : N M) : edges E (old i) j ↔ lo j = 0 ∧ IU4102.val E i.v (hi j).v := by
    simp [edges,old,t2,t3,t4]
  constructor
  · constructor
    · rintro ⟨j,l,r⟩
      exact ⟨j.v,(test j).mp l,r⟩
    · rintro ⟨j,l,r⟩
      let a : N M := ⟨j,(IU4101.matrixType ml l).2⟩
      exact ⟨a,(test a).mpr l,r⟩
  · constructor
    · rintro ⟨j,e,r⟩
      have p := (edge j).mp e
      have eq : old (hi j) = j := by unfold old; rw [←p.1,pair_split]
      exact ⟨(hi j).v,p.2,(old_read _ _ _ _ _).mp (eq.symm ▸ r)⟩
    · rintro ⟨j,e,r⟩
      let a : N M := ⟨j,(IU4101.matrixType me e).2⟩
      refine ⟨old a,(edge _).mpr ?_,(old_read _ _ _ _ _).mpr r⟩
      exact ⟨lo_cp _ _,(hi_cp _ _).symm ▸ e⟩

theorem output_children (E P z x t : M.obj) (k n b : N M) :
    EdgeHit E P z x t (outputBit k n b) ↔ ∃ q : N M, S k < lo q ∧
      M.mem (traceGate q).v t ∧ ¬ payloadObservation P z x (traceRecord k q) n b := by
  have h (g : N M) : edges E (outputBit k n b) g ↔
      ∃ q : N M, S k < lo q ∧ g = contrary k n b q := by
    simp [edges,outputBit,t2,t3,t4]
  constructor
  · rintro ⟨g,e,r⟩
    obtain ⟨q,l,rfl⟩ := (h g).mp e
    exact ⟨q,l,(contrary_read _ _ _ _ _ _ _ _).mp r⟩
  · rintro ⟨q,l,r⟩
    exact ⟨_,(h _).mpr ⟨q,l,rfl⟩,(contrary_read _ _ _ _ _ _ _ _).mpr r⟩

theorem contrary_children (E P z x t : M.obj) (k n b q : N M) :
    EdgeHit E P z x t (contrary k n b q) ↔
      (¬ M.mem (traceGate q).v t) ∨ payloadObservation P z x (traceRecord k q) n b := by
  have h (g : N M) : edges E (contrary k n b q) g ↔
      g = notTrace q ∨ g = payloadBit (traceRecord k q) n b := by
    simp [edges,contrary,t2,t3,t4]
  constructor
  · rintro ⟨g,e,r⟩
    rcases (h g).mp e with rfl|rfl
    · exact .inl ((not_trace_read _ _ _ _ _).mp r)
    · exact .inr ((payload_bit_read _ _ _ _ _ _ _).mp r)
  · rintro (h₁|h₂)
    · exact ⟨_,(h _).mpr (.inl rfl),(not_trace_read _ _ _ _ _).mpr h₁⟩
    · exact ⟨_,(h _).mpr (.inr rfl),(payload_bit_read _ _ _ _ _ _ _).mpr h₂⟩

theorem not_trace_children (E P z x t : M.obj) (q : N M) :
    EdgeHit E P z x t (notTrace q) ↔ M.mem (traceGate q).v t := by
  have h (g : N M) : edges E (notTrace q) g ↔ g = old (traceGate q) := by
    simp [edges,notTrace,t2,t3,t4]
  constructor
  · rintro ⟨g,e,r⟩
    rw [(h g).mp e] at r
    exact (old_read _ _ _ _ _).mp r
  · intro t
    exact ⟨_,(h _).mpr rfl,(old_read _ _ _ _ _).mpr t⟩

theorem bit_inputs (P : RawPlan M) {C R z x P₀ K : M.obj} (basis : Refined P C R)
    (za : M.mem z P.a) (zv : IU4102.void z) (hx : M.mem x P.X)
    (raw : IU311Internal.Raw M P₀ K) (L : M.obj) (i n b : N M) :
    TestHit P z P₀ L R x (payloadBit i n b) ↔ bit (view M (outputAt P₀ z x i)) n = opposite b := by
  exact (exists_congr fun j => and_congr_left'
    (by simp [inputs,payloadBit] : inputs P z P₀ L (payloadBit i n b) j ↔
      wrongPoolPrefix P z P₀ (cp i (cp n b)) j)).trans
      (actual_wrong_pool_prefix P basis za zv hx raw i n b)

theorem semantics (P : RawPlan M) {C R z x P₀ K : M.obj} (basis : Refined P C R)
    (za : M.mem z P.a) (zv : IU4102.void z) (hx : M.mem x P.X) (raw : IU311Internal.Raw M P₀ K)
    {E L t : M.obj} (me : IU4101.Matrix M.omega E) (ml : IU4101.Matrix M.omega L)
    (oldEval : IU4101.Eval M.omega R E L x t) (g : N M) :
    truth P₀ z x t g ↔ ¬ TestHit P z P₀ L R x g ∧ ¬ EdgeHit E P₀ z x t g := by
  by_cases h0 : lo g = 0
  · have e : old (hi g) = g := by unfold old; rw [←h0,pair_split]
    rw [←e,old_read]
    have h := old_hits P (P₀:=P₀) (z:=z) (R:=R) (x:=x) (t:=t) me ml (hi g)
    rw [h.1,h.2]
    exact oldEval.2 _ (hi g).ok
  by_cases h1 : lo g = 1
  · have e : payloadBit (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g))) = g := by
      unfold payloadBit
      rw [pair_split,pair_split,←h1,pair_split]
    rw [←e,payload_bit_read,bit_inputs P basis za zv hx raw]
    have no : ¬ EdgeHit E P₀ z x t (payloadBit (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g)))) := by
      rintro ⟨c,u,_⟩
      simp [edges,payloadBit,t2,t3,t4] at u
    rw [and_iff_left no]
    exact (not_opposite_bit _ _ _).symm
  by_cases h2 : lo g = t2 M
  · have e : notTrace (hi g) = g := by unfold notTrace; rw [←h2,pair_split]
    rw [←e,not_trace_read,not_trace_children]
    have no : ¬ TestHit P z P₀ L R x (notTrace (hi g)) := by
      rintro ⟨j,u,_⟩
      simp [inputs,notTrace,t2] at u
    rw [and_iff_right no]
  by_cases h3 : lo g = t3 M
  · have e : contrary (lo (hi g)) (lo (hi (hi g))) (lo (hi (hi (hi g)))) (hi (hi (hi (hi g)))) = g := by
      unfold contrary
      rw [pair_split,pair_split,pair_split,←h3,pair_split]
    rw [←e,contrary_read,contrary_children]
    have no : ¬ TestHit P z P₀ L R x
        (contrary (lo (hi g)) (lo (hi (hi g))) (lo (hi (hi (hi g)))) (hi (hi (hi (hi g))))) := by
      rintro ⟨j,u,_⟩
      simp [inputs,contrary,t2,t3] at u
    rw [and_iff_right no]
    exact ⟨fun ⟨a,b⟩ e => e.elim (fun na => na a) b,
      fun e => ⟨Classical.byContradiction (fun na => e (.inl na)),fun b => e (.inr b)⟩⟩
  by_cases h4 : lo g = t4 M
  · have e : outputBit (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g))) = g := by
      unfold outputBit
      rw [pair_split,pair_split,←h4,pair_split]
    rw [←e,output_bit_read,output_children]
    have no : ¬ TestHit P z P₀ L R x (outputBit (lo (hi g)) (lo (hi (hi g))) (hi (hi (hi g)))) := by
      rintro ⟨j,u,_⟩
      simp [inputs,outputBit,t2,t3,t4] at u
    rw [and_iff_right no]
    exact ⟨fun h ⟨q,l,t,ne⟩ => ne (h q l t),
      fun h q l t => Classical.byContradiction (fun ne => h ⟨q,l,t,ne⟩)⟩
  · have no : ¬ TestHit P z P₀ L R x g := by
      rintro ⟨j,e,_⟩
      simp [inputs,h0,h1] at e
    have nv : ¬ EdgeHit E P₀ z x t g := by
      rintro ⟨j,e,_⟩
      simp [edges,h0,h2,h3,h4] at e
    simp [truth,h0,h1,h2,h3,h4,no,nv]

def chosenRecord (P z X Q : M.obj) (k : N M) :=
  selection (witnessedPlan P z X Q (S k)) (S k)

/-- On the original signed raw basis, the actual selected bottom
    record at every physical slot has a single uniform Borel bit
    readout. Every finite witness is a true least-extension trace. -/
theorem actual_selected_bottom_bits (P : RawPlan M) {C R z P₀ K Q : M.obj}
    (basis : Refined P C R) (za : M.mem z P.a) (zv : IU4102.void z)
    (raw : IU311Internal.Raw M P₀ K) (tests : IU311Internal.Tests M (tailDomain M) M.empty Q)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q P₀) :
    ∃ E L, IU4101.Matrix M.omega E ∧ IU4101.Matrix M.omega L ∧ IU4101.Founded M.omega E ∧
      ∀ x, M.mem x P.X → ∃ t, IU4101.Eval M.omega R E L x t ∧
        ∀ k n b : N M, M.mem (outputBit k n b).v t ↔
          payloadObservation P₀ z x (chosenRecord P₀ z x Q k) n b := by
  obtain ⟨E₀,L₀,me,ml,wf,source⟩ := actual_least_trace_circuit P basis za zv raw Q
  obtain ⟨E,mE,ee⟩ := IU4101Dictionary.actual_matrix (edges E₀) (edges_code E₀)
  obtain ⟨L,mL,el⟩ := IU4101Dictionary.actual_matrix (inputs P z P₀ L₀) (inputs_code P z P₀ L₀)
  refine ⟨E,L,mE,mL,actual_foundation wf ee mE,fun x hx => ?_⟩
  obtain ⟨t,e₀,_,readTrace⟩ := source x hx
  obtain ⟨T,tt⟩ := sep M.omega (truth_code (V.const P₀) (V.const z) (V.const x) (V.const t) (Num.norm (V.root M)))
  have readT (g : N M) : M.mem g.v T ↔ truth P₀ z x t g := by rw [tt,and_iff_right g.ok,asN_v]
  refine ⟨T,⟨fun j hj => ((tt _).mp hj).1,fun j jw => ?_⟩,fun k n b => ?_⟩
  · let i : N M := ⟨j,jw⟩
    have ht : (∃ k, IU4102.val L j k ∧ IU4102.row R k x) ↔ TestHit P z P₀ L₀ R x i := by
      constructor
      · rintro ⟨k,v,r⟩
        let a : N M := ⟨k,(IU4101.matrixType mL v).2⟩
        exact ⟨a,(el i a).mp v,r⟩
      · rintro ⟨a,v,r⟩
        exact ⟨a.v,(el i a).mpr v,r⟩
    have he : (∃ k, IU4102.val E j k ∧ M.mem k T) ↔ EdgeHit E₀ P₀ z x t i := by
      constructor
      · rintro ⟨k,v,r⟩
        let a : N M := ⟨k,(IU4101.matrixType mE v).2⟩
        exact ⟨a,(ee i a).mp v,(readT a).mp r⟩
      · rintro ⟨a,v,r⟩
        exact ⟨a.v,(ee i a).mpr v,(readT a).mpr r⟩
    change M.mem i.v T ↔ _
    exact (readT i).trans ((semantics P basis za zv hx raw me ml e₀ i).trans
      (and_congr (not_congr ht.symm) (not_congr he.symm)))
  · rw [readT,output_bit_read]
    constructor
    · intro all
      obtain ⟨q,hq,h⟩ := trace_word_exists (z:=z) (X:=x) raw tests good (S k)
      have early : S k < lo q := hq.symm ▸ next (S k)
      have r := all q early ((readTrace q).mpr h)
      change payloadObservation P₀ z x (selection (look q (S k)) (S k)) n b at r
      rwa [trace_word_exact raw tests good h _ early] at r
    · intro h q ql qt
      have e := trace_word_exact raw tests good ((readTrace q).mp qt) _ ql
      unfold traceRecord chosenRecord at *
      rwa [e]


end IU4101OutputBitCircuit
