import IU4101FiniteTreeExtension
import IU4102JointSpace

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101SingleMatching IU4101SingleTreeDock IU4101FiniteTreeExtension
open IU4101FreeSlotAction IU4102.Native Classical
noncomputable section
namespace IU4101OrderedTemporaryCompletion
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def take (w n : N M) := tab n (look w)

theorem take_code {w n : Γ → N M} (dw : Num A w) (dn : Num A n) :
    Num A (fun t => take (w t) (n t)) :=
  dn.tab (dw.up.look (Num.norm (V.last A)))

theorem take_read (w n : N M) {j : N M} (h : j < n) : look (take w n) j = look w j :=
  look_tab (a:=look w) (graph_exists ((Num.const w).look (Num.norm (V.root M)))) h

theorem take_meets (w n p q : N M) :
    Meets (take w n) p q ↔ ∃ j : N M, j < n ∧ look w j = cp p q := by
  unfold Meets
  have e : lo (take w n) = n := lo_tab _ _
  rw [e]
  exact exists_congr (fun j => ⟨fun ⟨h,r⟩ => ⟨h,(take_read w n h).symm.trans r⟩,
    fun ⟨h,r⟩ => ⟨h,(take_read w n h).trans r⟩⟩)

theorem take_step_meets (w j p q : N M) :
    Meets (take w (S j)) p q ↔
      Meets (appendPair (take w j) (lo (look w j)) (hi (look w j))) p q := by
  rw [take_meets,meets_append,take_meets]
  constructor
  · rintro ⟨k,h,e⟩
    rcases ltS.mp h with rfl|less
    · exact .inr ⟨by rw [e,lo_cp],by rw [e,hi_cp]⟩
    · exact .inl ⟨k,less,e⟩
  · rintro (⟨k,h,e⟩|⟨rfl,rfl⟩)
    · exact ⟨k,IU823FO.trans h (next _),e⟩
    · exact ⟨j,next _,(IU4101DenseMixed.pair_split _).symm⟩

def ParentAlready (P : RawPlan M) (L W : M.obj) (old p q : N M) :=
  ∃ v s t : N M, active P v ∧ Meets old (cp v s) (cp v t) ∧
    PhysicalParent M.omega P.a L W (rank P.I (lo p)) (hi p).v (rank P.I v) s.v ∧
    PhysicalParent M.omega P.a L W (rank P.I (lo p)) (hi q).v (rank P.I v) t.v

def SimpleStep (P : RawPlan M) (L W : M.obj) (old p q : N M) :=
  active P (lo p) ∧ SameRank p q ∧
  (Meets old p q ∨
    (¬ SourceUsed old p ∧ ¬ TargetUsed old q ∧
      (unaddressed P.a L (rank P.I (lo p)) ∨ ∃ (u : M.obj) (d : N M),
        M.mem u P.a ∧ IU4102.rel L u d.v (rank P.I (lo p)) ∧
        (d = 0 ∨ ParentAlready P L W old p q))))

def Ordered (P : RawPlan M) (L W : M.obj) (w : N M) : Prop :=
  ∀ j : N M, j < lo w →
    TargetClosed P L W (take w j) ∧
    (∀ p q : N M, Meets (take w j) p q → SameRank p q) ∧
    SimpleStep P L W (take w j) (lo (look w j)) (hi (look w j))

theorem one_from_schedule {P : RawPlan M} {L W U : M.obj}
    (trees : AddressTrees M.omega P.a L W) (act : TreeAction M.omega P.a L W U)
    {old p q : N M} (prev : Completes P.a P.I U old) (cl : TargetClosed P L W old)
    (same : ∀ p q, Meets old p q → SameRank p q) (next : SimpleStep P L W old p q) :
    ∃ V : M.obj, TreeAction M.omega P.a L W V ∧ Completes P.a P.I V (appendPair old p q) := by
  obtain ⟨r,sp,had|⟨ss,tt,fr|⟨u,d,ua,atD,zero|parents⟩⟩⟩ := next
  · refine ⟨U,act,?_⟩
    intro s t qj i ia vi
    rcases (meets_append _ _ _ _ _).mp qj with oldj|⟨rfl,rfl⟩
    · exact prev _ _ oldj i ia vi
    · exact prev _ _ had i ia vi
  · let idx := lo p
    let k := hi p
    let l := hi q
    have eqp : cp idx k = p := IU4101DenseMixed.pair_split p
    have eqq : cp idx l = q := (congrArg (fun e => cp e l) sp).trans (IU4101DenseMixed.pair_split q)
    have ra := active_mem r
    obtain ⟨j,hj⟩ := act.defined ra k.ok
    let x : N M := ⟨j,(act.types hj).2.2⟩
    have hx : ¬ TargetUsed old (cp idx x) := by
      rintro ⟨f,fx⟩
      have hidx : lo f = idx := (same f _ fx).trans (lo_cp _ _)
      have fv := prev f (cp idx x) fx _ ra (hidx.symm ▸ r)
      rw [hi_cp] at fv
      have e : hi f = k := N.ext (act.distinct fv hj)
      have ep : f = p := (IU4101DenseMixed.pair_split f).symm.trans (by rw [hidx,e,eqp])
      exact ss ⟨_,ep ▸ fx⟩
    obtain ⟨F,g,ext⟩ := actual_free_extension r fr act prev same x l hj hx (eqq.symm ▸ tt)
    exact ⟨F,g,by rwa [eqp,eqq] at ext⟩
  · let h := lo p
    let k := hi p
    let l := hi q
    have ep : cp h k = p := IU4101DenseMixed.pair_split p
    have eq : cp h l = q := (congrArg (fun e => cp e l) sp).trans (IU4101DenseMixed.pair_split q)
    obtain ⟨V,hV,ok⟩ := actual_addressed_step trees ua r atD act prev cl same
      (ep.symm ▸ ss) (eq.symm ▸ tt) (.inl zero)
    exact ⟨V,hV,by rwa [ep,eq] at ok⟩
  · let h := lo p
    let k := hi p
    let l := hi q
    have ep : cp h k = p := IU4101DenseMixed.pair_split p
    have eq : cp h l = q := (congrArg (fun e => cp e l) sp).trans (IU4101DenseMixed.pair_split q)
    obtain ⟨i,a,b,ia,ab,ka,lb⟩ := parents
    have v := prev _ _ ab (rank P.I i) (active_mem ia) (by rwa [lo_cp])
    rw [hi_cp,hi_cp] at v
    obtain ⟨V,hV,ok⟩ := actual_addressed_step trees ua r atD act prev cl same
      (ep.symm ▸ ss) (eq.symm ▸ tt) (.inr ⟨_,a,b,ka,lb,v⟩)
    exact ⟨V,hV,by rwa [ep,eq] at ok⟩

/-- Genuine internal finite fold of original same-carrier tree
actions, with no restriction to externally standard finite size.
The finite original schedule has its ancestors earlier and
is allowed to repeat an already matched pair. -/
theorem temporary_completion_ordered {P : RawPlan M} {L W : M.obj}
    (trees : AddressTrees M.omega P.a L W) {w : N M} (ready : Ordered P L W w) :
    ∃ U, TreeAction M.omega P.a L W U ∧ Completes P.a P.I U w := by
  obtain ⟨Banks,bank⟩ := bankSpace P.H M.omega P.a L W
  let F (j : N M) := j ≤ lo w → ∃ U, M.mem U Banks ∧ Completes P.a P.I U (take w j)
  have code : IU823FO.D (base M) (fun t => F (asN M t)) := by
    let j := Num.norm (V.root M)
    apply (j.le (Num.const (lo w))).imp
    apply IU823FO.D.ex
    let U := V.last (base M)
    exact (U.mem (V.const Banks)).and
      (completes_code (V.const P.a) (V.const P.I) U (take_code (Num.const w) j.up))
  have proved : ∀ j : N M, F j := by
    intro j
    apply IU823FO.D.ind (r:=F) code _ _ j
    · intro _
      obtain ⟨U,u,_⟩ := identityAction P.H M.omega P.a L W
      refine ⟨U,(bank _).mpr u,?_⟩
      intro p q h
      obtain ⟨i,lt,_⟩ := (take_meets _ _ _ _).mp h
      exact (lt0 _ lt).elim
    · intro j ih last
      have h : j < lo w := Sle.mp last
      obtain ⟨U,ub,prev⟩ := ih (le_of_lt h)
      obtain ⟨cl,same,step⟩ := ready j h
      obtain ⟨V,v,more⟩ := one_from_schedule trees ((bank _).mp ub) prev cl same step
      exact ⟨V,(bank _).mpr v,fun p q pq => more p q ((take_step_meets _ _ _ _).mp pq)⟩
  obtain ⟨U,ub,done⟩ := proved (lo w) (.inl rfl)
  exact ⟨U,(bank _).mp ub,fun p q pq => done p q ((take_meets _ _ _ _).mpr pq)⟩

end IU4101OrderedTemporaryCompletion
