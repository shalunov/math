import IU4102LockedRows
import IU4102MoveAtSplit
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U h f g h' b D₀ D₂ Y x y π V₀ V₁ T m n t : V}
variable {priv₀ local₀ local₂ : Prop}

/-- The finite permutation can move only private middle labels. -/
def LockedPermutation (w k c₀ f U b π : V) : Prop :=
  LocalPermutation w π ∧
  (∀ t, t ∈ w → (∀ n, val f n t → Incident c₀ n) → val π t t) ∧
  ∀ n t d, n ∈ b → val f n t → Shifted k U f t d → val π t d

theorem LockedPermutation.outside (perm : LockedPermutation w k c₀ f U b π)
    (tw : t ∈ w) (away : ¬ ∃ n, val f n t) : val π t t :=
  perm.2.1 t tw fun n nt => (away ⟨n,nt⟩).elim

theorem LockedPermutation.incident (perm : LockedPermutation w k c₀ f U b π)
    (gf : maps f w w) (fi : inj f) (inc : Incident c₀ n) (nt : val f n t) : val π t t :=
  perm.2.1 t (typed gf nt).2 fun m mt => fi n m t nt mt ▸ inc

theorem LockedPermutation.wing (perm : LockedPermutation w k c₀ f U b π)
    (gf : maps f w w) (fi : inj f) (gh : WingLabels w c₃ c₀ f g h')
    (fg : ApartRows f g) (mt : val h' m t) : val π t t := by
  apply perm.2.1 t (typed gh.labels mt).2
  intro n nt
  obtain ⟨q,_,qn⟩ := (gh.identify gf fi fg mt nt).mp rfl
  exact ⟨q,qn⟩

/-- Extend the desired shifts one slot at a time. If either end of a
shift is protected then the two ends coincide, so each exchange leaves
all protected labels fixed even outside the finite block. -/
theorem JointBanks.lockedPermutation (H : ZF V) (hw : omega w)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (fixed : Stationary U₀)
    (joint : JointBanks w a L W k i j c₃ c₀ h p₀ h h e₂ e₀ U₀ U)
    (gf : maps f w w) (fi : inj f) (bw : b ∈ w) :
    ∃ π, LockedPermutation w k c₀ f U b π := by
  have guard {t d : V} (shift : Shifted k U f t d)
      (lock : (∀ n, val f n t → Incident c₀ n) ∨ (∀ n, val f n d → Incident c₀ n)) :
      t = d := by
    obtain ⟨m,n,mn,nt,md⟩ := shift
    have inc : Incident c₀ m :=
      lock.elim (fun e => (joint.incidence mn).mpr (e n nt)) (fun e => e m md)
    cases joint.lockIncident wing mid fixed inc mn
    exact unique gf nt md
  refine stepInduction H hw (fun l => ∃ π, LockedPermutation w k c₀ f U l π)
    (ex (both (localPermutationF 2 0) (both
      (.all (.imp (.mem 0 3) (.imp (.all (.imp (valF 5 0 1) (incidentF 6 0))) (valF 1 0 0))))
      (.all (.all (.all (.imp (.mem 2 4) (.imp (valF 6 2 1)
        (.imp (shiftedF 8 9 6 1 0) (valF 3 1 0))))))))))
    (push w (push f (push c₀ (push k fun _ => U))))
    (by intro; simp only [LockedPermutation,exS,andS,localPermutationS,sat,incidentS,shiftedS,valS,push])
    ?_ ?_ b bw
  · intro l lw empty
    obtain ⟨π,gπ,read⟩ := idGraph (A := el w) (B := el w) H ⟨w,fun _ => Iff.rfl⟩ (fun _ e => e)
    have id' (m : V) (mw : m ∈ w) := (read m m).mpr ⟨mw,rfl⟩
    exact ⟨π,⟨⟨gπ,fun m n t mt nt => ((read m t).mp mt).2.symm.trans ((read n t).mp nt).2,
      fun m mw => ⟨m,id' m mw⟩⟩,l,lw,fun m n mn _ => ((read m n).mp mn).2.symm⟩,
      fun t tw _ => id' t tw,fun n _ _ nl => (empty n nl).elim⟩
  rintro l s lw _ ls ⟨π,gπ,stay,prev⟩
  obtain ⟨t,lt⟩ := total gf lw
  by_cases hit : ∃ d, Shifted k U f t d
  · obtain ⟨d,td⟩ := hit
    have dw : d ∈ w := by
      obtain ⟨_,_,_,_,md⟩ := td
      exact (typed gf md).2
    obtain ⟨ρ,gr,pick,keep⟩ := gπ.exchangeInto H hw (typed gf lt).2 dw
    refine ⟨ρ,gr,?_,?_⟩
    · intro u uw still
      by_cases ut : u = t
      · subst u
        cases guard td (.inl still)
        exact pick
      by_cases ud : u = d
      · subst u
        cases guard td (.inr still)
        exact pick
      exact keep _ _ (stay u uw still) ut ud
    intro n u v ns nu uv
    rcases (ls n).mp ns with nl|rfl
    · have ne : u ≠ t := by
        intro eq
        subst u
        exact irref H l ((fi _ _ _ nu lt) ▸ nl)
      exact keep _ _ (prev _ _ _ nl nu uv) ne (fun e => ne ((uv.rigid joint.right gf fi td).mpr e))
    cases unique gf lt nu
    exact ((td.rigid joint.right gf fi uv).mp rfl) ▸ pick
  refine ⟨π,gπ,stay,?_⟩
  intro n u v ns nu uv
  rcases (ls n).mp ns with nl|rfl
  · exact prev _ _ _ nl nu uv
  cases unique gf lt nu
  exact (hit ⟨v,uv⟩).elim

/-- Read the prescribed middle block, all shared middle slots and the
entire original wing from a single transformed stream. -/
def LockedRead (w I z o k b c₃ c₀ f x y D₂ Y : V) : Prop :=
  (∀ n t v, n ∈ b → val f n t → rel Y k n v → TrialCell w I z o y k t v) ∧
  (∀ n t v, Incident c₀ n → val f n t → rel D₂ k n v → TrialCell w I z o y k t v) ∧
  ∀ g h' D₀, WingLabels w c₃ c₀ f g h' → ApartRows f g →
    LabelRead w I z o k h' D₀ x → LabelRead w I z o k h' D₀ y

theorem JointBanks.lockedMotion (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (fixed : Stationary U₀)
    (joint : JointBanks w a L W k i j c₃ c₀ h p₀ h h e₂ e₀ U₀ U)
    (ka : k ∈ a) (gf : maps f w w) (fi : inj f) (mv : DiagramMove w a L W U D₂ Y)
    (centre : LabelRead w I z o k f D₂ x) (bw : b ∈ w) :
    ∃ π, LockedPermutation w k c₀ f U b π ∧ ∀ r y,
      DigitMotion w I z o π r → ReadCoordinates w r x y →
      LockedRead w I z o k b c₃ c₀ f x y D₂ Y := by
  obtain ⟨π,perm⟩ := joint.lockedPermutation H trees.nats wing mid fixed gf fi bw
  refine ⟨π,perm,?_⟩
  intro r y dig read
  refine ⟨centre.movedAtSplit H trees.nats num trees (joint.lockBelow fixed) ka gf mv dig read perm.2.2,
    ?_,?_⟩
  · intro n t v inc nt nv
    have tw := (typed gf nt).2
    exact dig.carriesAtSplit H trees.nats num read tw tw (perm.incident gf fi inc nt) (centre _ _ _ nt nv)
  intro g h' D₀ gh fg one n t v nt nv
  have tw := (typed gh.labels nt).2
  exact dig.carriesAtSplit H trees.nats num read tw tw (perm.wing gf fi gh fg nt) (one _ _ _ nt nv)

theorem JointBanks.applyLockedMotion (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (fixed : Stationary U₀)
    (joint : JointBanks w a L W k i j c₃ c₀ h p₀ h h e₂ e₀ U₀ U)
    (ka : k ∈ a) (gf : maps f w w) (fi : inj f) (mv : DiagramMove w a L W U D₂ Y)
    (gx : maps x w w) (centre : LabelRead w I z o k f D₂ x) (bw : b ∈ w) :
    ∃ π y r, LockedPermutation w k c₀ f U b π ∧ DigitMotion w I z o π r ∧
      ReadCoordinates w r x y ∧ LockedRead w I z o k b c₃ c₀ f x y D₂ Y := by
  obtain ⟨π,perm,get⟩ := joint.lockedMotion H trees num wing mid fixed ka gf fi mv centre bw
  obtain ⟨r,dig,ri⟩ := digitMotion H trees.nats num perm.1.1
  obtain ⟨_,op,run⟩ := coordinateProjection H trees.nats dig.1 ri
  obtain ⟨y,xy⟩ := total op.fn gx
  have read := ((run _ _).mp xy).2
  exact ⟨π,y,r,perm,dig,read,get _ _ dig read⟩

theorem MovingSections.lockedMotion (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (fixed : Stationary U₀)
    (joint : JointBanks w a L W k i j c₃ c₀ h p₀ h h e₂ e₀ U₀ U)
    (ka : k ∈ a) (gf : maps f w w) (fi : inj f) (mv : DiagramMove w a L W U D₂ Y)
    (gh : WingLabels w c₃ c₀ f g h') (fg : ApartRows f g)
    (one : LabelRead w I z o k h' D₀ x) (centre : LabelRead w I z o k f D₂ x)
    (sections : MovingSections w I z o k h' f V₀ V₁ T x) (bw : b ∈ w) :
    ∃ y, maps y w w ∧ FullSection w I z o k h' f V₀ V₁ T y ∧ LabelRead w I z o k h' D₀ y ∧
      (∀ n t v, n ∈ b → val f n t → rel Y k n v → TrialCell w I z o y k t v) ∧
      (∀ n t v, Incident c₀ n → val f n t → rel D₂ k n v → TrialCell w I z o y k t v) := by
  obtain ⟨π,perm,get⟩ := joint.lockedMotion H trees num wing mid fixed ka gf fi mv centre bw
  obtain ⟨y,r,dig,read,yes⟩ := sections π perm.1
  obtain ⟨block,shared,all'⟩ := get r y dig read
  exact ⟨y,read.1,yes,all' _ _ _ gh fg one,block,shared⟩

variable {e N X p s d Y₀ : V}

/-- In a prescribed chart neighborhood, meet the test with the whole
wing row unchanged. All incident middle slots are retained as well. -/
theorem MovingSections.lockedAtSplit (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (fixed : Stationary U₀)
    (joint : JointBanks w a L W k i j c₃ c₀ h p₀ h h e₂ e₀ U₀ U)
    (gf : maps f w w) (fi : inj f) (mv : DiagramMove w a L W U D₂ Y)
    (gh : WingLabels w c₃ c₀ f g h') (fg : ApartRows f g)
    (one : LabelRead w I z o k h' D₀ x) (centre : LabelRead w I z o k f D₂ x)
    (sections : MovingSections w I z o k h' f V₀ V₁ T x)
    (same : SameSplit k D₀ Y₀) (sy₀ : val V₀ s Y₀) (sy : val V₁ s Y) (dw : d ∈ w) (bw : b ∈ w) :
    ∃ r Z₀ Z, maps r w w ∧ SameWord s r d ∧ Passes w T r ∧ val V₀ r Z₀ ∧ val V₁ r Z ∧
      SameSplit k D₀ Z₀ ∧ KeepsCells k b Y Z ∧
      ∀ n v, Incident c₀ n → (rel D₂ k n v ↔ rel Z k n v) := by
  have hw := trees.nats
  obtain ⟨l,lw,all'⟩ := slotBound H hw num bank dw
  obtain ⟨c,cw,lc,bc⟩ := jointLength H hw lw bw
  obtain ⟨y,gy,yes,left,block,shared⟩ :=
    sections.lockedMotion H trees num wing mid fixed joint ka gf fi mv gh fg one centre cw
  obtain ⟨yl,yr,seed⟩ := (full.exactRange _ _).mp ⟨s,sy₀,sy⟩
  obtain ⟨A,sp₀⟩ := splitChart H hw num chart.space yl k gh.labels
  obtain ⟨C,sp⟩ := splitChart H hw num chart.space yr k gf
  obtain ⟨Y₁,yy₁⟩ := total sp₀.chart gy
  obtain ⟨Y₂,yy₂⟩ := total sp.chart gy
  have all'' : ∀ q i m n, q ∈ d → CellPosition w I z o N q i m n → m ∈ c ∧ n ∈ c :=
    fun _ _ _ _ qd pos => ⟨lc _ (all' _ _ _ _ qd pos).1,lc _ (all' _ _ _ _ qd pos).2⟩
  have left' := left.transfer same
  obtain ⟨_,near₀⟩ := sp₀.fixedBlock H hw ka chart yy₁ cw
    (fun n t v _ => left' n t v) all''
  obtain ⟨marks,near⟩ := sp.fixedBlock H hw ka chart yy₂ cw block all''
  have pair' := sp₀.typedPair H ka ki ij sp mid.common gh seed yy₁ yy₂
  have in₀ := (typed sp₀.chart yy₁).2
  have in₁ := (typed sp.chart yy₂).2
  obtain ⟨t,_,st,ty₁,ty₂⟩ := full.reopen _ _ _ _ _ _ sy₀ sy in₀ in₁ pair' dw near₀ near
  have den := yes.denseAtSplit H hw num chart full ka gh.labels gf yl in₁ gy left' (sp.produces ka yy₂)
  have wingEq := left'.equalRowAtSplit H hw num ka gh.labels gy ((chart.space _).mp yl)
    ((chart.space _).mp in₀) (sp₀.produces ka yy₁)
  obtain ⟨q,Z₀,Z,gq,tq,pass,qz₀,qz,eq₀,eq⟩ := den _ _ _ _ ty₁ ty₂ wingEq (fun _ => Iff.rfl) dw
  refine ⟨q,Z₀,Z,gq,st.trans tq,pass,qz₀,qz,fun u => (same u).trans (eq₀ u),marks.weaken bc eq,?_⟩
  intro n v inc
  obtain ⟨u,un⟩ := inc
  have nw := (typed mid.common.labels un).2
  obtain ⟨t,nt⟩ := total gf nw
  have keep (r : V) (nr : rel D₂ k n r) : rel Z k n r :=
    (relReplace eq n r).mp ((sp.atSlot ka yy₂ nt).mpr (shared _ _ _ ⟨u,un⟩ nt nr))
  refine ⟨keep v,fun nv => ?_⟩
  obtain ⟨r,nr⟩ := mv.source.cellAt ka nw
  exact ((chart.space _).mp (typed full.graphs.2 qz).2).cellUnique (keep r nr) nv ▸ nr

#print axioms LockedPermutation.outside
#print axioms LockedPermutation.incident
#print axioms LockedPermutation.wing
#print axioms JointBanks.lockedPermutation
#print axioms JointBanks.lockedMotion
#print axioms JointBanks.applyLockedMotion
#print axioms MovingSections.lockedMotion
#print axioms MovingSections.lockedAtSplit
end IU4102.Native
