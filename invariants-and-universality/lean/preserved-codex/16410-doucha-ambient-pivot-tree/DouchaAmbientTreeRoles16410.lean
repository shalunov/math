import DouchaAmbientTreeReconstruction16410

/-! Preserve the original factor choices of every residue and the old
flag-only laws. Literal base status at the replaced node's marked
endpoints is a genuine separate test, not inferred from slimness. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 90000000
set_option maxRecDepth 22000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem selected_first_row_only_own_node {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t r A m ranks v : M.obj}
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (tN : M.mem t N) (vN : M.mem v N)
    (vnz : v ≠ M.empty)
    (hit : M.mem (M.app lo v) A) : t = v := by
  have iv : InNode M lo hi v (M.app lo v) :=
    ⟨T.nonempty_nonroot _ vN vnz,not_self M _⟩
  rcases selected_row_inside_class G bank tN vN hit iv with e|a
  · exact e
  · exact ((((bank.read _).mp hit).2.1.1.2) ((G.strict _ _ tN vN vnz a).1)).elim

theorem selected_last_row_only_own_node {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t r A m ranks v j : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (tN : M.mem t N) (vN : M.mem v N) (vnz : v ≠ M.empty)
    (he : M.app hi v = M.succ j) (hit : M.mem j A) : t = v := by
  have jn := ((bank.read _).mp hit).1
  have jw := M.omega_ord.1 _ hn _ jn
  have iv : InNode M lo hi v j := by
    refine ⟨he.symm ▸ (M.mem_succ _ _).mpr (.inr rfl),?_⟩
    rcases (M.mem_succ _ _).mp (he ▸ T.nonempty_nonroot _ vN vnz) with h|eq
    · exact cut_not_reverse jw h
    · exact fun h => not_self M _ (eq ▸ h)
  rcases selected_row_inside_class G bank tN vN hit iv with e|a
  · exact e
  · have jt := ((bank.read _).mp hit).2.1.1.1
    rcases (M.mem_succ _ _).mp (he ▸ (G.strict _ _ tN vN vnz a).2) with lt|eq
    · exact (cut_not_reverse jw lt jt).elim
    · exact (not_self M _ (eq ▸ jt)).elim

structure OriginalResidueRoles (M : ZFCModel.{0}) (L R old new N depth paths lo hi : M.obj) : Prop where
  left : ∀ v, M.mem v N →
    (∀ j, NodeResidue M N depth paths lo hi v j → M.mem (M.app old j) L) →
    ∀ j, NodeResidue M N depth paths lo hi v j → M.mem (M.app new j) L
  right : ∀ v, M.mem v N →
    (∀ j, NodeResidue M N depth paths lo hi v j → M.mem (M.app old j) R) →
    ∀ j, NodeResidue M N depth paths lo hi v j → M.mem (M.app new j) R

theorem ambient_pivot_preserve_roles {U : GroupCode M}
    {B L R F n q N space parent depth paths lo hi val t r A m ranks cur new qo qn pat ps corr : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi) (tN : M.mem t N)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (P : AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new qo qn pat ps corr)
    (simple : ∀ j, M.mem j n → M.mem (M.app r j) B → M.app r j = U.id)
    (overlap : ∀ w, M.mem w L → M.mem w R → M.mem w B)
    (fSide : F = L ∨ F = R)
    (fOld : ∀ j, M.mem j A → M.mem (M.app r j) F)
    (fNew : ∀ j, M.mem j A → M.mem (M.app pat j) F) :
    OriginalResidueRoles M L R r pat N depth paths lo hi ∧
      ∀ v, M.mem v N → v ≠ t → ∀ j, NodeResidue M N depth paths lo hi v j →
        M.app pat j = M.app r j := by
  classical
  have oldOutside (v : M.obj) (vN : M.mem v N) (nv : v ≠ t)
      (j : M.obj) (jv : NodeResidue M N depth paths lo hi v j) : ¬M.mem j A := by
    intro h
    exact nv (selected_row_unique_residue G bank tN vN h jv).symm
  refine ⟨⟨?_,?_⟩,fun v vN nv j jv =>
    P.unchosen _ (insertion_residue_row hn T vN jv) (oldOutside v vN nv j jv)⟩
  · intro v vN arm j jv
    have jn := insertion_residue_row hn T vN jv
    by_cases h : M.mem j A
    · rcases fSide with left|right
      · exact left ▸ fNew j h
      · exact ((((bank.read _).mp h).2.2) (simple j jn (overlap _ (arm j jv) (right ▸ fOld j h)))).elim
    · exact (P.unchosen _ jn h).symm ▸ arm j jv
  · intro v vN arm j jv
    have jn := insertion_residue_row hn T vN jv
    by_cases h : M.mem j A
    · rcases fSide with left|right
      · exact ((((bank.read _).mp h).2.2) (simple j jn (overlap _ (left ▸ fOld j h) (arm j jv)))).elim
      · exact right ▸ fNew j h
    · exact (P.unchosen _ jn h).symm ▸ arm j jv

/-- If a replacement newly puts a base value at a selected old
endpoint, retaining its original flag is legal exactly when the
original flag was already zero. There is no requirement elsewhere. -/
def SelectedEndpointTests (M : ZFCModel.{0}) (B pat flags lo hi t A : M.obj) : Prop :=
  (M.mem (M.app lo t) A → M.mem (M.app pat (M.app lo t)) B → M.app flags (M.app lo t) = M.empty) ∧
    ∀ j, M.app hi t = M.succ j → M.mem j A → M.mem (M.app pat j) B → M.app flags j = M.empty

theorem ambient_pivot_old_endpoint_flags {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t r A m ranks cur new qo qn pat ps corr flags : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi) (tN : M.mem t N)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (P : AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new qo qn pat ps corr)
    (old : ∀ v, M.mem v N → v ≠ M.empty → EndsZero M B r flags lo hi v) :
    (∀ v, M.mem v N → v ≠ M.empty → v ≠ t → EndsZero M B pat flags lo hi v) ∧
    ((∀ v, M.mem v N → v ≠ M.empty → EndsZero M B pat flags lo hi v) ↔
      (t ≠ M.empty → SelectedEndpointTests M B pat flags lo hi t A)) := by
  have keep (v : M.obj) (vN : M.mem v N) (nz : v ≠ M.empty)
      (gate : v = t → SelectedEndpointTests M B pat flags lo hi t A) :
      EndsZero M B pat flags lo hi v := by
    classical
    constructor
    · intro vB
      have jn := collapse_cut_below hn (T.hiMap.2 _ vN).1 (T.nonempty_nonroot _ vN nz)
      by_cases h : M.mem (M.app lo v) A
      · have e := selected_first_row_only_own_node T G bank tN vN nz h
        subst v
        exact (gate rfl).1 h vB
      · exact (old _ vN nz).1 ((P.unchosen _ jn h) ▸ vB)
    · intro j hj jB
      have jn := insertion_predecessor_row hn (hj ▸ (T.hiMap.2 _ vN).1)
      by_cases h : M.mem j A
      · have e := selected_last_row_only_own_node hn T G bank tN vN nz hj h
        subst v
        exact (gate rfl).2 _ hj h jB
      · exact (old _ vN nz).2 _ hj ((P.unchosen _ jn h) ▸ jB)
  exact ⟨fun v vN nz diff => keep v vN nz (fun e => (diff e).elim),
    ⟨fun h nz => ⟨fun _ => (h _ tN nz).1,fun j hj _ => (h _ tN nz).2 j hj⟩,
      fun h v vN nz => keep v vN nz (fun e => h (e ▸ nz))⟩⟩

theorem ambient_pivot_local_law_iff {U : GroupCode M}
    {B L R n q N space parent depth paths lo hi val t r A m ranks cur new qo qn pat ps corr flags : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (tN : M.mem t N)
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (P : AmbientSelectedPivot M U n m A ranks cur (M.app lo t) (M.app hi t) r q new qo qn pat ps corr)
    (old : EvalLocalLaw M B L R n r flags N depth paths lo hi)
    (roles : OriginalResidueRoles M L R r pat N depth paths lo hi) :
    EvalLocalLaw M B L R n pat flags N depth paths lo hi ↔
      (t ≠ M.empty → SelectedEndpointTests M B pat flags lo hi t A) := by
  have e := (ambient_pivot_old_endpoint_flags hn T old.geometry tN bank P old.endpoints).2
  exact ⟨fun law => e.mp law.endpoints,fun ok => ⟨old.geometry,e.mpr ok,
    fun v vN => (old.factor v vN).imp (roles.left v vN) (roles.right v vN),
    old.components,old.neighbors⟩⟩

end IU16410.DouchaMixed
