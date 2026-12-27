import IU4101EarlySemanticChain
import IU4102RelativeSuccessorBase

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ChartLift
open IU4101SuccessorPrefix IU4101SemanticSuccessor IU4101RootedSuccessorReadout IU4101EarlySemanticChain
open IU4102.Native Classical
noncomputable section
namespace IU4101ParentedSuccessorReadout
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 30000000
set_option maxRecDepth 11000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- Read the earlier physical slot from the fixed parent plane. The
    index is a natural in the original model, not an ambient numeral. -/
def parentIndex (Z r k : M.obj) : Option (N M) :=
  if h : ∃ n : N M, ParentCoord Z k r n.v then some h.choose else none

theorem parentIndex_none {Z i r k : M.obj}
    (pl : ParentPlan M.omega i Z) (rank : ∀ l s n, ParentCoord Z l s n → s = r) :
    parentIndex Z r k = none ↔ ¬ ∃ s n, ParentCoord Z k s n := by
  unfold parentIndex
  split
  · rename_i yes
    constructor
    · intro e
      cases e
    · intro no
      exact (no ⟨r,yes.choose.v,yes.choose_spec⟩).elim
  · rename_i no
    exact ⟨fun _ ⟨s,n,h⟩ => no ⟨⟨n,(pl.typed _ _ _ h).2.2⟩,rank _ _ _ h ▸ h⟩,fun _ => rfl⟩

theorem parentIndex_some {Z i r k : M.obj} {n : N M}
    (pl : ParentPlan M.omega i Z) :
    parentIndex Z r k = some n ↔ ParentCoord Z k r n.v := by
  unfold parentIndex
  split
  · rename_i yes
    refine ⟨fun e => (Option.some.inj e) ▸ yes.choose_spec,fun h => ?_⟩
    congr 1
    have e := (pl.unique _ _ _ _ _ yes.choose_spec h).2
    exact N.ext e
  · rename_i no
    constructor
    · intro e
      cases e
    · intro h
      exact (no ⟨n,h⟩).elim

def parentValue (b : ValueBank M) (Z r D : M.obj) (k : N M) : Option M.obj :=
  (parentIndex Z r k.v).map (b.value D)

/-- For a parent plane with one actual earlier rank, the original
    history kernel is literal option equality in the checked earlier
    value bank. The graph restrictions' rosters are not replaced. -/
theorem parent_kernel_semantic {b : ValueBank M} {B E C Z r i j R S D U J J' : M.obj}
    (pl : ParentPlan M.omega i Z)
    (rank : ∀ l s n, ParentCoord Z l s n → s = r)
    (rj : M.mem r j)
    (hR : IU4102.fam R (IU4102.el j)) (hS : IU4102.fam S (IU4102.el j))
    (goodR : ∀ s f, IU4102.val R s f → RankedRoster M.omega C s f)
    (goodS : ∀ s f, IU4102.val S s f → RankedRoster M.omega C s f)
    (pr : IU4103.past J j R) (ps : IU4103.past J' j S)
    (v : IU4102.val B D J) (u : IU4102.val B U J')
    (compare : Compare b B E r)
    (k l : N M) :
    ParentKernel E Z R S k.v l.v ↔ parentValue b Z r D k = parentValue b Z r U l := by
  obtain ⟨f,rf⟩ := IU4103.total hR rj
  obtain ⟨t,st⟩ := IU4103.total hS rj
  have check := compare v u ((IU4103.valPast pr).mp rf).2 ((IU4103.valPast ps).mp st).2
  have hist {R₀ f₀ : M.obj} (gR : IU4102.fam R₀ (IU4102.el j))
      (g₀ : RankedRoster M.omega C r f₀) (rf₀ : IU4102.val R₀ r f₀)
      (m : N M) {s x : M.obj} (h : HistoryParent Z R₀ m.v s x) :
      ∃ n : N M, s = r ∧ parentIndex Z r m.v = some n ∧ x = read M f₀ n.v := by
    obtain ⟨n,g,addr,rg,gx⟩ := h
    have er := rank _ _ _ addr
    subst s
    have eg := IU4103.unique gR rg rf₀
    subst g
    let p : N M := ⟨n,(pl.typed _ _ _ addr).2.2⟩
    exact ⟨p,rfl,(parentIndex_some pl).mpr addr,(read_old g₀ gx).symm⟩
  constructor
  · rintro (⟨h,h'⟩|⟨s,x,y,h,h',e⟩)
    · simp only [parentValue,(parentIndex_none pl rank).mpr h,(parentIndex_none pl rank).mpr h',Option.map_none]
    · obtain ⟨n,er,kn,ex⟩ := hist hR (goodR _ _ rf) rf k h
      obtain ⟨m,_,lm,ey⟩ := hist hS (goodS _ _ st) st l h'
      subst s x y
      simpa only [parentValue,kn,lm,Option.map_some,Option.some.injEq] using (check n m).mp e
  · intro e
    cases kn : parentIndex Z r k.v with
    | none =>
      cases lm : parentIndex Z r l.v with
      | none => exact .inl ⟨(parentIndex_none pl rank).mp kn,(parentIndex_none pl rank).mp lm⟩
      | some m => simp [parentValue,kn,lm] at e
    | some n =>
      cases lm : parentIndex Z r l.v with
      | none => simp [parentValue,kn,lm] at e
      | some m =>
        have eq : b.value D n = b.value U m := by simpa only [parentValue,kn,lm,Option.map_some,Option.some.injEq] using e
        exact .inr ⟨r,_,_,⟨n.v,f,(parentIndex_some pl).mp kn,rf,legal_read_old (goodR _ _ rf) n.ok⟩,
          ⟨m.v,t,(parentIndex_some pl).mp lm,st,legal_read_old (goodS _ _ st) m.ok⟩,(check n m).mpr eq⟩

/-- Bind the fixed evaluator's successor graph, history graph, old
    masks, and common physical parent plane to the existing checked
    successor kernel. No tag, lift, or parent plane is manufactured. -/
theorem compare_with_parent {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p i j r Z : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (ia : M.mem i P.a) (ja : M.mem j P.a) (sj : IU4102.succ i j)
    (rj : M.mem r j) (jZ : IU4102.val T j Z)
    (rank : ∀ l s n, ParentCoord Z l s n → s = r)
    (b c : ValueBank M) (prior : Compare b B E i) (parent : Compare c B E r)
    {D U J J' f t : M.obj} (v : IU4102.val B D J) (u : IU4102.val B U J')
    (vf : IU4102.val J j f) (ut : IU4102.val J' j t) (k l : N M) :
    IU4102.rel E j (read M f k.v) (read M t l.v) ↔
      (successor b j).value D k = (successor b j).value U l ∧
      parentValue c Z r D k = parentValue c Z r U l := by
  let bank := diagram.toFixedBank
  let hw := bank.toFixedHardware
  obtain ⟨dx,left⟩ := (bank.eval _ _).mp v
  obtain ⟨ux,right⟩ := (bank.eval _ _).mp u
  obtain ⟨R,pr,rf,Z₁,d,f₀,g,h,e,j₁,vd,fr,vg,vh,ve,ar⟩ :=
    actual_successor_eval_read P left ja sj vf
  obtain ⟨R',ps,rt,Z₂,d',t₀,g',h',e',j₂,vd',tr,vg',vh',ve',at'⟩ :=
    actual_successor_eval_read P right ja sj ut
  have e₁ := IU4103.unique hw.layout.parents j₁ jZ
  have e₂ := IU4103.unique hw.layout.parents j₂ jZ
  have gg := IU4103.unique hw.first vg' vg
  have hh := IU4103.unique hw.second vh' vh
  have dd := IU4103.unique hw.defaults ve' ve
  subst Z₁ Z₂ g' h' e'
  have dom : (fun s : M.obj => s ∈ j ∧ IU4102.el P.a s) = IU4102.el j :=
    funext fun s => propext (and_iff_left_of_imp fun e => ha.1 j ja s e)
  have gR : IU4102.fam R (IU4102.el j) := dom ▸ IU4102.Native.familyPast left.1 pr
  have gS : IU4102.fam R' (IU4102.el j) := dom ▸ IU4102.Native.familyPast right.1 ps
  have goodR (s x : M.obj) (e : IU4102.val R s x) : RankedRoster M.omega C s x :=
    (left.2 _ _ (ha.1 j ja s (IU4103.typed gR e).1) ((IU4103.valPast pr).mp e).2).choose_spec.2.1
  have goodS (s x : M.obj) (e : IU4102.val R' s x) : RankedRoster M.omega C s x :=
    (right.2 _ _ (ha.1 j ja s (IU4103.typed gS e).1) ((IU4103.valPast ps).mp e).2).choose_spec.2.1
  have pl := hw.layout.plan j i Z jZ sj
  have fg := (bank.raw D).mp dx
  have tg := (bank.raw U).mp ux
  have dGraph := fg.successor j i d vd sj
  have tGraph := tg.successor j i d' vd' sj
  have dk := legal_read_old dGraph k.ok
  have tl := legal_read_old tGraph l.ok
  have eq := prior v u ((IU4103.valPast pr).mp fr).2 ((IU4103.valPast ps).mp tr).2
  have sym := (IU4101.towerEquiv P.H tw lad ha (.inl ia)).2.1
  have b₁ := selected_match (W:=read M d' l.v) b (goodR _ _ fr) (goodS _ _ tr)
    (IU4103.typed dGraph dk).2 eq
  have b₂ := selected_match (W:=read M d k.v) b (goodS _ _ tr) (goodR _ _ fr)
    (IU4103.typed tGraph tl).2 (fun l k => ⟨fun e => ((eq k l).mp (sym _ _ e)).symm,
      fun e => sym _ _ ((eq k l).mpr e.symm)⟩)
  have out := actualSuccessorSlotKernel P.H P.hw ha lad tw (.inl ja) sj hw.defaults hw.codes
    hw.reads pl gR gS goodR goodS (fun q s n m e e' => (rank _ q n e).trans (rank _ s m e').symm)
    (hw.tags _ _ _ vg vh) dGraph tGraph (goodR _ _ fr) (goodS _ _ tr) dk tl
    ((ar.2 _ _).mp (legal_read_old rf k.ok)).2 ((at'.2 _ _).mp (legal_read_old rt l.ok)).2
  have mark := parent_kernel_semantic pl rank rj gR gS goodR goodS pr ps v u parent k l
  have ed := read_old fg.family vd
  have et := read_old tg.family vd'
  change _ ↔ selected b D (read M (read M D j) k.v) =
    selected b U (read M (read M U j) l.v) ∧ _
  rw [ed,et]
  exact out.trans ⟨fun ⟨fwd,rev,pc⟩ =>
      ⟨M.ext _ _ fun y => ⟨b₁.mp fwd y,b₂.mp rev y⟩,mark.mp pc⟩,
    fun ⟨e,pc⟩ => ⟨b₁.mpr (fun _ h => e ▸ h),b₂.mpr (fun _ h => e.symm ▸ h),mark.mpr pc⟩⟩

end IU4101ParentedSuccessorReadout
