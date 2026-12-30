import SharpActualEMSupportedCuts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J : V.obj}

private theorem emOmegaExSat (U : V.obj) (v : Nat → V.obj) (p : Formula) :
    sharpClassSat V.mem (fun z => V.mem z U) v (emEx p) ↔
      ∃ x, V.mem x U ∧ sharpClassSat V.mem (fun z => V.mem z U) (push x v) p := by
  change (¬ ∀ x, V.mem x U → ¬ sharpClassSat V.mem (fun z => V.mem z U) (push x v) p) ↔ _
  exact ⟨fun h => Classical.byContradiction fun k => h fun x xu e => k ⟨x,xu,e⟩,
    fun ⟨x,xu,e⟩ h => h x xu e⟩

private theorem emOmegaAndSat (U : V.obj) (v : Nat → V.obj) (p r : Formula) :
    sharpClassSat V.mem (fun z => V.mem z U) v (emAnd p r) ↔
      sharpClassSat V.mem (fun z => V.mem z U) v p ∧
      sharpClassSat V.mem (fun z => V.mem z U) v r := by
  classical
  simp only [emAnd,sharpClassSat,imp_false,not_imp,Classical.not_not]

/-- Pull a witness in the transitive collapse back through the original
map. The formula after pullback is evaluated in the original carrier. -/
theorem sharp_actual_em_witness_into_hull
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (v : Nat → V.obj) (vh : ∀ n, V.mem (v n) H) (p : Formula)
    {x : V.obj} (xu : V.mem x U)
    (sat : sharpClassSat V.mem (fun z => V.mem z U) (push x v) p) :
    ∃ y, V.mem y H ∧ sharpClassSat V.mem (fun z => V.mem z U) (push y v) p := by
  have ex := (emOmegaExSat U v p).mpr ⟨x,xu,sat⟩
  obtain ⟨a,at',ha⟩ := (emOmegaExSat T _ p).mp
    ((sharp_actual_em_realized_theory q v vh (emEx p)).mp ex)
  obtain ⟨y,yh,rfl⟩ := q.onto _ at'
  have allH (n : Nat) : V.mem (push y v n) H := by
    cases n with
    | zero => exact yh
    | succ k => exact vh k
  have slots : (fun n => V.app F (push y v n)) = push (V.app F y) (fun n => V.app F (v n)) := by
    funext n
    cases n <;> rfl
  refine ⟨y,yh,(sharp_actual_em_realized_theory q _ allH p).mpr ?_⟩
  rw [slots]
  exact ha

/-- Every uniquely defined element of U with parameters in the actual
hull belongs to that hull, independently of its chosen presentation. -/
theorem sharp_actual_em_unique_into_hull
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (v : Nat → V.obj) (vh : ∀ n, V.mem (v n) H) (p : Formula)
    {x : V.obj} (xu : V.mem x U)
    (sat : sharpClassSat V.mem (fun z => V.mem z U) (push x v) p)
    (uniq : ∀ y, V.mem y U → sharpClassSat V.mem (fun z => V.mem z U) (push y v) p → y = x) :
    V.mem x H := by
  obtain ⟨y,yh,sy⟩ := sharp_actual_em_witness_into_hull q v vh p xu sat
  exact uniq y (q.hull.inside _ yh) sy ▸ yh

def sharpEMEmptyFormula : Formula := .all (.imp (.mem 0 1) .bot)

/-- At slots zero and one the sets are the successor and its input. -/
def sharpEMSuccFormula : Formula :=
  emAnd (.mem 1 0) (.all (emAnd (.imp (.mem 0 2) (.mem 0 1))
    (.imp (.mem 0 1) (.imp (.imp (.mem 0 2) .bot) (.eq 0 2)))))

def sharpEMInductiveFormula : Formula :=
  emAnd (emEx (emAnd (.mem 0 1) sharpEMEmptyFormula))
    (.all (.imp (.mem 0 1) (emEx (emAnd (.mem 0 2) sharpEMSuccFormula))))

/-- Characterize omega as the least inductive set. The comparison runs
only over the carrier, which is assumed to contain the actual omega. -/
def sharpEMOmegaFormula : Formula :=
  emAnd sharpEMInductiveFormula
    (.all (.imp sharpEMInductiveFormula (.all (.imp (.mem 0 2) (.mem 0 1)))))

theorem sharp_actual_em_empty_formula (tr : V.isTrans U) {x : V.obj}
    (xu : V.mem x U) (v : Nat → V.obj) :
    sharpClassSat V.mem (fun z => V.mem z U) (push x v) sharpEMEmptyFormula ↔
      x = V.empty := by
  change (∀ z, V.mem z U → V.mem z x → False) ↔ _
  constructor
  · intro h
    exact V.laws.ext _ _ fun z => ⟨fun zx => (h z (tr _ xu _ zx) zx).elim,
      fun ze => (V.laws.empty_spec _ ze).elim⟩
  · rintro rfl z _
    exact V.laws.empty_spec z

theorem sharp_actual_em_succ_formula (tr : V.isTrans U) {y x : V.obj}
    (yu : V.mem y U) (xu : V.mem x U) (v : Nat → V.obj) :
    sharpClassSat V.mem (fun z => V.mem z U) (push y (push x v)) sharpEMSuccFormula ↔
      y = V.succ x := by
  unfold sharpEMSuccFormula
  rw [emOmegaAndSat]
  change (V.mem x y ∧ ∀ z, V.mem z U → sharpClassSat V.mem (fun z => V.mem z U)
    (push z (push y (push x v))) (emAnd _ _)) ↔ _
  simp only [emOmegaAndSat,sharpClassSat,push]
  constructor
  · rintro ⟨xy,h⟩
    apply V.laws.ext
    intro z
    rw [V.mem_succ]
    constructor
    · intro zy
      by_cases zx : V.mem z x
      · exact .inl zx
      · exact .inr ((h z (tr _ yu _ zy)).2 zy zx)
    · rintro (zx|rfl)
      · exact (h z (tr _ xu _ zx)).1 zx
      · exact xy
  · rintro rfl
    refine ⟨(V.mem_succ _ _).mpr (.inr rfl),fun z _ =>
      ⟨fun zx => (V.mem_succ _ _).mpr (.inl zx),?_⟩⟩
    intro zs nz
    exact ((V.mem_succ _ _).mp zs).elim (fun zx => (nz zx).elim) id

theorem sharp_actual_em_inductive_formula (tr : V.isTrans U) {x : V.obj}
    (xu : V.mem x U) (v : Nat → V.obj) :
    sharpClassSat V.mem (fun z => V.mem z U) (push x v) sharpEMInductiveFormula ↔
      V.inductiveSet x := by
  unfold sharpEMInductiveFormula
  rw [emOmegaAndSat,emOmegaExSat]
  constructor
  · rintro ⟨⟨e,eu,h⟩,s⟩
    obtain ⟨ex,eh⟩ := (emOmegaAndSat _ _ _ _).mp h
    have eq := (sharp_actual_em_empty_formula tr eu _).mp eh
    refine ⟨eq ▸ ex,?_⟩
    intro n nx
    have nu := tr _ xu _ nx
    obtain ⟨u,uu,h⟩ := (emOmegaExSat _ _ _).mp (s n nu nx)
    obtain ⟨ux,uh⟩ := (emOmegaAndSat _ _ _ _).mp h
    exact (sharp_actual_em_succ_formula tr uu nu _).mp uh ▸ ux
  · rintro ⟨ex,h⟩
    have eu := tr _ xu _ ex
    refine ⟨⟨V.empty,eu,(emOmegaAndSat _ _ _ _).mpr
      ⟨ex,(sharp_actual_em_empty_formula tr eu _).mpr rfl⟩⟩,?_⟩
    intro n nu nx
    have sx := h n nx
    have su := tr _ xu _ sx
    exact (emOmegaExSat _ _ _).mpr ⟨_,su,(emOmegaAndSat _ _ _ _).mpr
      ⟨sx,(sharp_actual_em_succ_formula tr su nu _).mpr rfl⟩⟩

theorem sharp_actual_em_omega_formula (tr : V.isTrans U) (wu : V.mem V.omega U)
    {x : V.obj} (xu : V.mem x U) (v : Nat → V.obj) :
    sharpClassSat V.mem (fun z => V.mem z U) (push x v) sharpEMOmegaFormula ↔
      x = V.omega := by
  unfold sharpEMOmegaFormula
  rw [emOmegaAndSat,sharp_actual_em_inductive_formula tr xu]
  constructor
  · rintro ⟨hx,least⟩
    have sub := least V.omega wu
      ((sharp_actual_em_inductive_formula tr wu _).mpr V.laws.infinity.1)
    exact V.laws.ext _ _ fun z =>
      ⟨fun zx => sub z (tr _ xu _ zx) zx,V.laws.infinity.2 _ hx z⟩
  · rintro rfl
    refine ⟨V.laws.infinity.1,?_⟩
    intro y yu iy z _ zw
    exact V.laws.infinity.2 y ((sharp_actual_em_inductive_formula tr yu _).mp iy) z zw

theorem sharp_actual_em_succ_into_hull
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (tr : V.isTrans U) {x : V.obj} (xh : V.mem x H) (su : V.mem (V.succ x) U) :
    V.mem (V.succ x) H := by
  have xu := q.hull.inside _ xh
  exact sharp_actual_em_unique_into_hull q (V.env x) (fun _ => xh) sharpEMSuccFormula su
    ((sharp_actual_em_succ_formula tr su xu (V.env x)).mpr rfl)
    (fun y yu => (sharp_actual_em_succ_formula tr yu xu (V.env x)).mp)

/-- The actual model's omega and every one of its members are in H
and fixed by the given collapse map. Internal induction applies to
the set of members of omega lying in H. -/
theorem sharp_actual_em_omega_hull
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (tr : V.isTrans U) (wu : V.mem V.omega U) :
    V.mem V.omega H ∧ V.mem V.empty H ∧ V.sub V.omega H ∧
      V.app F V.omega = V.omega ∧ V.app F V.empty = V.empty ∧
      ∀ n, V.mem n V.omega → V.app F n = n := by
  obtain ⟨d,dh,_⟩ := q.onto γ q.inside.1
  have wh := sharp_actual_em_unique_into_hull q (V.env d) (fun _ => dh) sharpEMOmegaFormula wu
    ((sharp_actual_em_omega_formula tr wu wu _).mpr rfl)
    (fun y yu => (sharp_actual_em_omega_formula tr wu yu _).mp)
  have eu := tr _ wu _ V.laws.infinity.1.1
  have eh := sharp_actual_em_unique_into_hull q (V.env d) (fun _ => dh) sharpEMEmptyFormula eu
    ((sharp_actual_em_empty_formula tr eu _).mpr rfl)
    (fun y yu => (sharp_actual_em_empty_formula tr yu _).mp)
  obtain ⟨K,k⟩ := V.cut V.omega (V.env H) (fun s => V.mem (s 0) (s 1)) (by int16410)
  change ∀ n, V.mem n K ↔ V.mem n V.omega ∧ V.mem n H at k
  have ik : V.inductiveSet K := by
    refine ⟨(k _).mpr ⟨V.laws.infinity.1.1,eh⟩,?_⟩
    intro n nk
    obtain ⟨nw,nh⟩ := (k _).mp nk
    have sw := V.laws.infinity.1.2 _ nw
    exact (k _).mpr ⟨sw,sharp_actual_em_succ_into_hull q tr nh (tr _ wu _ sw)⟩
  have sub : V.sub V.omega H := fun n nw => ((k _).mp (V.laws.infinity.2 K ik _ nw)).2
  have seg : V.sub (V.succ V.omega) H := fun n ns =>
    ((V.mem_succ _ _).mp ns).elim (sub n) (fun eq => eq.symm ▸ wh)
  have fix := sharp_actual_em_fixed_segment (sharp_em_succ_ordinal V.omega_ord).1 seg
    q.trans q.map q.onto q.atomic
  have fixed (n : V.obj) (nw : V.mem n V.omega) := fix n ((V.mem_succ _ _).mpr (.inl nw))
  exact ⟨wh,eh,sub,fix _ ((V.mem_succ _ _).mpr (.inr rfl)),fixed _ V.laws.infinity.1.1,fixed⟩

end IU13B2.Dyadic.InternalTree.Loom
