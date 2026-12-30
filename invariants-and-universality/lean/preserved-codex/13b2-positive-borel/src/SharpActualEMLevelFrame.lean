import SharpActualEMSilverTrials
import SharpActualEMRestrictedTable
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 56000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A U T : V.obj} {I : V.obj → Prop}

-- Bounded frame clauses adapted from SharpActualEMMarkedClass,
-- SharpActualEMFrameRead and SharpActualEMFrameConstruction.
def sharpEMSeedSentence : Formula :=
  .all (.all (.imp (.mem 0 1) (sharpFEx (sharpBMap 0 4 2).compile)))

def sharpEMPushSentence : Formula :=
  .all (.all (.all (.imp (.mem 1 2) (.imp (sharpBMap 0 4 2).compile
    (sharpFEx (sharpFAnd (sharpBMap 0 5 3).compile
      (sharpBAssignmentPush 3 5 6 1 0 2).compile))))))

theorem sharp_actual_em_seed_sentence (tr : ∀ x y, I x → V.mem y x → I y)
    (w : Nat → V.obj) (wc : ∀ k, I (w k)) (om : w 1 = V.omega) :
    sharpClassSat V.mem I w sharpEMSeedSentence ↔
      ∀ Y, I Y → ∀ x, I x → V.mem x Y → ∃ b, I b ∧ V.Map b V.omega Y := by
  change (∀ Y, I Y → ∀ x, I x → V.mem x Y →
    sharpClassSat V.mem I (push x (push Y w)) (sharpFEx (sharpBMap 0 4 2).compile)) ↔ _
  refine forall_congr' fun Y => imp_congr_right fun yc => forall_congr' fun x =>
    imp_congr_right fun xc => imp_congr_right fun _ => ?_
  rw [sharp_sat_exist_class]
  refine exists_congr fun b => and_congr_right fun bc => ?_
  have s := sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push wc yc) xc) bc
  rw [(sharpBMap 0 4 2).absolute I tr _ s,sharp_bmap_sat]
  change V.Map b (w 1) Y ↔ _
  rw [om]

theorem sharp_actual_em_push_sentence (tr : ∀ x y, I x → V.mem y x → I y)
    (w : Nat → V.obj) (wc : ∀ k, I (w k)) (om : w 1 = V.omega) (zero : w 2 = V.empty) :
    sharpClassSat V.mem I w sharpEMPushSentence ↔
      ∀ Y, I Y → ∀ x, I x → ∀ a, I a → V.mem x Y → V.Map a V.omega Y →
        ∃ b, I b ∧ V.Map b V.omega Y ∧ sharpAssignmentPush V a b x := by
  change (∀ Y, I Y → ∀ x, I x → ∀ a, I a → V.mem x Y →
    sharpClassSat V.mem I (push a (push x (push Y w))) (sharpBMap 0 4 2).compile →
    sharpClassSat V.mem I (push a (push x (push Y w)))
      (sharpFEx (sharpFAnd (sharpBMap 0 5 3).compile
        (sharpBAssignmentPush 3 5 6 1 0 2).compile))) ↔ _
  refine forall_congr' fun Y => imp_congr_right fun yc => forall_congr' fun x =>
    imp_congr_right fun xc => forall_congr' fun a => imp_congr_right fun ac =>
    imp_congr_right fun _ => ?_
  let s := push a (push x (push Y w))
  have sc : ∀ k, I (s k) :=
    sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push wc yc) xc) ac
  have old : sharpClassSat V.mem I s (sharpBMap 0 4 2).compile ↔ V.Map a V.omega Y := by
    rw [(sharpBMap 0 4 2).absolute I tr _ sc,sharp_bmap_sat]
    change V.Map a (w 1) Y ↔ _
    rw [om]
  rw [old]
  refine imp_congr_right fun am => ?_
  rw [sharp_sat_exist_class]
  refine exists_congr fun b => and_congr_right fun bc => ?_
  have tc := sharp_inner_env_push sc bc
  rw [sharp_sat_and_class,(sharpBMap 0 5 3).absolute I tr _ tc,sharp_bmap_sat,
    (sharpBAssignmentPush 3 5 6 1 0 2).absolute I tr _ tc]
  refine and_congr ?_ (sharp_bassignment_push_sat (push b s) 3 5 6 1 0 2 om zero am)
  change V.Map b (w 1) Y ↔ _
  rw [om]

/-- The target assignment facts require only two transferred formulas.
Both are proved at the source, with no assignment parameters from T. -/
theorem sharp_actual_em_old_assignment_sentences
    (w : Nat → V.obj) (wc : ∀ k, sharpLiteralConstructible V A (w k))
    (om : w 1 = V.omega) (zero : w 2 = V.empty) :
    sharpClassSat V.mem (sharpLiteralConstructible V A) w sharpEMSeedSentence ∧
      sharpClassSat V.mem (sharpLiteralConstructible V A) w sharpEMPushSentence := by
  have Z := sharp_actual_em_inner_zf V A
  refine ⟨(sharp_actual_em_seed_sentence Z.transitive w wc om).mpr ?_,
    (sharp_actual_em_push_sentence Z.transitive w wc om zero).mpr ?_⟩
  · intro Y yc x _ xy
    have em : V.Map V.empty V.empty Y :=
      ⟨fun _ h => (V.laws.empty_spec _ h).elim,fun _ h => (V.laws.empty_spec _ h).elim⟩
    obtain ⟨b,bc,bm,_⟩ := sharp_inner_pad Z yc Z.zero xy V.laws.infinity.1.1 em
    exact ⟨b,bc,bm⟩
  · intro Y yc x _ a ac xy am
    exact sharp_inner_push_assignment Z yc ac xy am

-- The bounded part of SharpMarkedNewDefSemantics uses only transitivity.
private theorem emFrameRowsRead (tr : ∀ x y, I x → V.mem y x → I y)
    (J : SharpTruthFrame V U A) (W : V.obj) (sc : ∀ k, I (sharpNewFrameParams J J.S W k)) :
    sharpClassSat V.mem I (sharpNewFrameParams J J.S W) sharpFNewRows ↔
      ∀ x, V.mem x W ↔ I x ∧
        ∃ c a, V.mem c J.C ∧ V.mem a J.E ∧ sharpFrameDefines J c a x := by
  let s := sharpNewFrameParams J J.S W
  have one (x : V.obj) (xc : I x) :
      sharpClassSat V.mem I (push x s) (sharpFIff (.mem 0 3)
        (sharpFAnd (SharpBoundedFormula.allMem 0 (.mem 0 5)).compile
          (sharpBInnerDef.rename sharpNewDefRowSlots).compile)) ↔
      (V.mem x W ↔ ∃ c a, V.mem c J.C ∧ V.mem a J.E ∧ sharpFrameDefines J c a x) := by
    let t := push x s
    have tc (i : Nat) : I (t i) := by
      cases i with | zero => exact xc | succ i => exact sc i
    have tests : sharpClassSat V.mem I t
        (sharpFAnd (SharpBoundedFormula.allMem 0 (.mem 0 5)).compile
          (sharpBInnerDef.rename sharpNewDefRowSlots).compile) ↔
        ∃ c a, V.mem c J.C ∧ V.mem a J.E ∧ sharpFrameDefines J c a x := by
      rw [sharp_sat_and_class, (SharpBoundedFormula.allMem 0 (.mem 0 5)).absolute I tr t tc,
        (sharpBInnerDef.rename sharpNewDefRowSlots).absolute I tr t tc, SharpBoundedFormula.rename_sat]
      change (V.sub x U ∧ sharpBInnerDef.sat V (t ∘ sharpNewDefRowSlots)) ↔ _
      have tt : t ∘ sharpNewDefRowSlots =
          push x (push U (push J.C (push J.E (push J.S (push V.omega (V.env V.empty)))))) := by
        funext n
        rcases n with _|_|_|_|_|_|n <;> rfl
      rw [tt]
      exact ⟨fun ⟨sub,b⟩ => (sharp_binner_def_sat J sub).mp b,fun ⟨c,a,cc,ae,h⟩ => by
        have sub : V.sub x U := fun k hk => ((h k).mp hk).1
        exact ⟨sub,(sharp_binner_def_sat J sub).mpr ⟨c,a,cc,ae,h⟩⟩⟩
    unfold sharpFIff
    rw [sharp_sat_and_class]
    change ((_ → sharpClassSat V.mem I t _) ∧ (sharpClassSat V.mem I t _ → _)) ↔ _
    rw [tests]
    exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
  change (∀ x, I x → sharpClassSat V.mem I (push x s) _) ↔ _
  exact ⟨fun h x => ⟨fun hx => by
    have xc := tr _ _ (sc 2) hx
    exact ⟨xc,((one x xc).mp (h x xc)).mp hx⟩,
    fun ⟨xc,j⟩ => ((one x xc).mp (h x xc)).mpr j⟩,
    fun h x xc => (one x xc).mpr ⟨fun j => ((h x).mp j).2,fun j => (h x).mpr ⟨xc,j⟩⟩⟩

/-- The only separation instance used to recognize Def rows. The seven
parameters are a stock of environments, U, S, omega, zero, code, and
assignment, in that order starting at slot zero. -/
def sharpEMRowTest : SharpBoundedFormula := .someMem 1
  ((sharpBAssignmentPush 3 5 6 8 0 1).and (sharpBPairMember 4 7 0))

def sharpEMRowSlots : Nat → Nat := push 0 (fun n => n+2)

def sharpEMRowSepBody : Formula :=
  sharpFEx (.all (sharpFIff (.mem 0 1) (sharpFAnd (.mem 0 3)
    (sharpRename sharpEMRowSlots sharpEMRowTest.compile))))

def sharpEMRowSepSentence : Formula :=
  .all (.all (.all (.all (.all (.all (.all sharpEMRowSepBody))))))

private theorem emSepBody (s : Nat → V.obj) :
    sharpClassSat V.mem I s sharpEMRowSepBody ↔
      ∃ B, I B ∧ ∀ x, I x → (V.mem x B ↔ V.mem x (s 1) ∧
        sharpClassSat V.mem I (push x s) sharpEMRowTest.compile) := by
  unfold sharpEMRowSepBody
  rw [sharp_sat_exist_class]
  refine exists_congr fun B => and_congr_right fun _ => ?_
  change (∀ x, I x → sharpClassSat V.mem I (push x (push B s))
    (sharpFIff (.mem 0 1) (sharpFAnd (.mem 0 3)
      (sharpRename sharpEMRowSlots sharpEMRowTest.compile)))) ↔ _
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  have slots : push x (push B s) ∘ sharpEMRowSlots = push x s := by
    funext n
    cases n <;> rfl
  refine (sharp_class_iff _ _ _ _ _).trans (iff_congr Iff.rfl ?_)
  refine (sharp_sat_and_class _ _ _ _ _).trans (and_congr Iff.rfl ?_)
  exact (sharp_class_rename _ _ _ _ _).trans (by rw [slots])

theorem sharp_actual_em_old_row_sep (v : Nat → V.obj)
    (vc : ∀ n, sharpLiteralConstructible V A (v n)) :
    sharpClassSat V.mem (sharpLiteralConstructible V A) v sharpEMRowSepSentence := by
  intro a ac c cc e ec o oc S sc U' uc E hc
  let s := push E (push U' (push S (push o (push e (push c (push a v))))))
  have valid : ∀ n, sharpLiteralConstructible V A (s n) :=
    sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push
      (sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push vc ac) cc) ec) oc) sc) uc) hc
  obtain ⟨B,bc,rb⟩ := sharp_marked_separation V A U' uc sharpEMRowTest.compile s (fun i _ => valid i)
  exact (emSepBody (I := sharpLiteralConstructible V A) s).mpr ⟨B,bc,fun x _ => rb x⟩

theorem sharp_actual_em_frame_row_in
    (tr : ∀ x y, I x → V.mem y x → I y)
    (w : Nat → V.obj) (wc : ∀ n, I (w n)) (sep : sharpClassSat V.mem I w sharpEMRowSepSentence)
    (J : SharpTruthFrame V U A) (uc : I U) (ec : I J.E) (sc : I J.S)
    (oc : I V.omega) (zc : I V.empty) {c a B : V.obj}
    (cc : I c) (ae : V.mem a J.E) (r : sharpFrameDefines J c a B) : I B := by
  have ac := tr _ _ ec ae
  let s := push J.E (push U (push J.S (push V.omega (push V.empty (push c (push a w))))))
  have valid : ∀ n, I (s n) :=
    sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push
      (sharp_inner_env_push (sharp_inner_env_push (sharp_inner_env_push wc ac) cc) zc) oc) sc) uc) ec
  have ex := sep a ac c cc V.empty zc V.omega oc J.S sc U uc J.E ec
  obtain ⟨B',bc,rb⟩ := (emSepBody (I := I) s).mp ex
  have eq : B = B' := V.laws.ext _ _ fun x => by
    by_cases xc : I x
    · rw [r x,rb x xc,sharpEMRowTest.absolute I tr _ (sharp_inner_env_push valid xc)]
      refine and_congr_right fun _ => ?_
      unfold sharpEMRowTest
      rw [SharpBoundedFormula.sat_someMem]
      refine exists_congr fun t => and_congr_right fun _ => ?_
      rw [SharpBoundedFormula.sat_and]
      exact (and_congr (sharp_bassignment_push_sat (push t (push x s)) 3 5 6 8 0 1 rfl rfl (J.env _ ae))
        (sharp_bpair_member_sat (push t (push x s)) 4 7 0)).symm
    · exact ⟨fun xb => (xc (tr _ _ uc ((r x).mp xb).1)).elim,
        fun xb => (xc (tr _ _ bc xb)).elim⟩
  exact eq.symm ▸ bc


/-- Read the actual nonempty marked Def instruction. Every row over
the restricted stock is present by one bounded separation instance.
The right side records exactly which two stocks must be available
to run the converse direction. -/
theorem sharp_actual_em_nonempty_def
    (tr : ∀ x y, I x → V.mem y x → I y)
    (w : Nat → V.obj) (wc : ∀ n, I (w n)) (sep : sharpClassSat V.mem I w sharpEMRowSepSentence)
    (J : SharpTruthFrame V U A) (root : SharpFrameRootSyntax J)
    (codes : SharpEMParserRoots V J.C) (seed : ∃ a, V.mem a J.E)
    (full : ∀ a, V.mem a J.E ↔ I a ∧ V.Map a V.omega U)
    (W : V.obj) (ok : ∀ k, I (sharpNewDefParameters J W k)) :
    sharpClassSat V.mem I (sharpNewDefParameters J W) sharpFNewDef ↔
      I J.E ∧ I J.S ∧ sharpLiteralMarkedDef V A U W := by
  refine (sharp_actual_em_frame_read tr J root W ok full sharpFNewRows).trans ?_
  refine and_congr_right fun ec => and_congr_right fun sc => ?_
  have t : ∀ n, I (sharpNewFrameParams J J.S W n) := by
    rw [← sharp_new_frame_candidate]
    exact sharp_inner_env_push (sharp_inner_env_push ok ec) sc
  refine (emFrameRowsRead tr J W t).trans ?_
  have inRows (X : V.obj)
      (h : ∃ c a, V.mem c J.C ∧ V.mem a J.E ∧ sharpFrameDefines J c a X) : I X := by
    obtain ⟨c,a,cc,ae,r⟩ := h
    exact sharp_actual_em_frame_row_in tr w wc sep J (ok 1) ec sc (ok 3) (ok 4)
      (tr _ _ (ok 2) cc) ae r
  have rows (Z : V.obj) (lit : sharpLiteralMarkedDef V A U Z) (X : V.obj) :
      V.mem X Z ↔ I X ∧ ∃ c a, V.mem c J.C ∧ V.mem a J.E ∧ sharpFrameDefines J c a X :=
    (sharp_actual_em_frame_rows J root codes seed lit X).trans
      ⟨fun h => ⟨inRows X h,h⟩,And.right⟩
  constructor
  · intro h
    obtain ⟨W',lit,_⟩ := sharp_literal_marked_def_exists_unique V A U
    have eq : W = W' := V.laws.ext _ _ fun X => (h X).trans (rows W' lit X).symm
    exact eq.symm ▸ lit
  · exact rows W

theorem sharp_actual_em_step_sound
    (tr : ∀ x y, I x → V.mem y x → I y)
    (w : Nat → V.obj) (wc : ∀ n, I (w n)) (zero : w 2 = V.empty)
    (sep : sharpClassSat V.mem I w sharpEMRowSepSentence)
    (frames : ∀ Y, I Y → Y ≠ V.empty → ∃ J, SharpEMFrameAt V I w Y A J)
    (Y W : V.obj) (yc : I Y) (zc : I W) (h : sharpEMReadStep V I w Y W) :
    sharpMarkedDefBase V A Y W := by
  rcases (sharp_actual_em_base_cases tr w wc zero yc zc).mp h with empty|⟨ne,sat⟩
  · exact .inl empty
  obtain ⟨J,j⟩ := frames Y yc ne
  have valid : ∀ k, I (sharpNewDefParameters J W k) := by
    rw [j.params]
    exact sharp_inner_env_push (sharp_inner_env_push wc yc) zc
  rw [← j.params] at sat
  exact .inr ⟨ne,((sharp_actual_em_nonempty_def tr w wc sep J j.root j.codes j.seed
    j.full W valid).mp sat).2.2⟩

private theorem emMountedFrame
    {I : V.obj → Prop} {w : Nat → V.obj} {K : V.obj} (G : SharpEMGrammarAt V A w K)
    (J : SharpTruthFrame V U A)
    (jC : J.C = w 0) (jEL : J.EL = w 3) (jER : J.ER = w 4)
    (jML : J.ML = w 5) (jMR : J.MR = w 6) (jM : J.Mk = w 7)
    (jl : J.Fl = w 9) (jr : J.Fr = w 10) (jb : J.Bdy = w 11)
    (seed : ∃ a, V.mem a J.E) (full : ∀ a, V.mem a J.E ↔ I a ∧ V.Map a V.omega U) :
    SharpEMFrameAt V I w U A J := by
  have ji (e k i : V.obj) (h : V.mem (V.ordered (V.ordered e k) i) J.C) : V.mem i V.omega := by
    obtain ⟨_,_,_,_,_,_,_,io,eq,_⟩ := G.codes.valid _ (jC ▸ h)
    exact (ordered_inj (M := V) eq).2.symm ▸ io
  have root : SharpFrameRootSyntax J := ⟨ji,
    jC.symm ▸ jEL.symm ▸ G.el,jC.symm ▸ jER.symm ▸ G.er,
    jC.symm ▸ jML.symm ▸ G.ml,jC.symm ▸ jMR.symm ▸ G.mr,
    jC.symm ▸ jM.symm ▸ G.mk,jC.symm ▸ jl.symm ▸ G.fl,
    jC.symm ▸ jr.symm ▸ G.fr,jC.symm ▸ jb.symm ▸ G.body⟩
  refine ⟨?_,root,jC.symm ▸ G.codes,seed,full⟩
  intro W
  funext n
  rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|_|n
  · rfl
  · rfl
  · exact jC
  · exact G.omega.symm
  · exact G.zero.symm
  · exact jEL
  · exact jER
  · exact jML
  · exact jMR
  · exact jM
  · exact G.marked.symm
  · exact jl
  · exact jr
  · exact jb
  · exact (G.tail n).symm

/-- Construct the bounded parser on the exact stock cut out of T.
Its ranked satisfaction table exists externally. The history reader
itself, when true, forces this same table to be an element of T. -/
theorem sharp_actual_em_transitive_frame
    {w : Nat → V.obj} {K : V.obj} (G : SharpEMGrammarAt V A w K)
    (tr : V.isTrans T) (wt : ∀ n, V.mem (w n) T)
    (seed : sharpClassSat V.mem (fun x => V.mem x T) w sharpEMSeedSentence)
    (pushes : sharpClassSat V.mem (fun x => V.mem x T) w sharpEMPushSentence)
    (ut : V.mem U T) (ne : U ≠ V.empty) :
    ∃ J, SharpEMFrameAt V (fun x => V.mem x T) w U A J := by
  let I := fun x => V.mem x T
  have trans (x y : V.obj) (xt : I x) (yx : V.mem y x) : I y := tr _ xt _ yx
  obtain ⟨E,full⟩ := sharp_actual_em_restricted_stock T U
  obtain ⟨D,R,B,L,P,Q,H,S,nodes,rank,children,atom,quant,left,right,body,truth⟩ :=
    sharp_actual_em_restricted_table U E (w 0) K (w 3) (w 4) (w 5) (w 6) (w 7) A
      (w 9) (w 10) (w 11) G.rank G.lower
  have closed (a x : V.obj) (ae : V.mem a E) (xu : V.mem x U) :
      ∃ b, V.mem b E ∧ sharpAssignmentPush V a b x := by
    obtain ⟨at',am⟩ := (full a).mp ae
    obtain ⟨b,bt,bm,up⟩ := (sharp_actual_em_push_sentence trans w wt G.omega G.zero).mp
      pushes U ut x (tr _ ut _ xu) a at' xu am
    exact ⟨b,(full b).mpr ⟨bt,bm⟩,up⟩
  let J : SharpTruthFrame V U A :=
    ⟨w 0,E,D,R,w 3,w 4,w 5,w 6,w 7,w 9,w 10,w 11,B,L,P,Q,H,S,
      nodes,fun a ae => ((full a).mp ae).2,closed,rank,children,atom,quant,left,right,body,truth⟩
  have existsX : ∃ x, V.mem x U := Classical.byContradiction fun no =>
    ne (V.laws.ext _ _ fun x => ⟨fun h => (no ⟨x,h⟩).elim,fun h => (V.laws.empty_spec _ h).elim⟩)
  obtain ⟨x,xu⟩ := existsX
  obtain ⟨a,at',am⟩ := (sharp_actual_em_seed_sentence trans w wt G.omega).mp
    seed U ut x (tr _ ut _ xu) xu
  exact ⟨J,emMountedFrame G J rfl rfl rfl rfl rfl rfl rfl rfl rfl
    ⟨a,(full a).mpr ⟨at',am⟩⟩ full⟩

end IU13B2.Dyadic.InternalTree.Loom
