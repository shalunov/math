import IU4102HiddenKeyFits
import IU4102NewClassMoved

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J p f B : M.obj}
variable {n₀ n₁ w₀ w₁ : N M}

open IU4101RecordKeyFilter IU4101DualSuccessorPlacement
variable {H : M.obj} {low up downBits upBits : N M}


theorem filterConstant (p : Prop) : D A (fun _ => p) := by
  by_cases h : p
  · exact ((D.no A).neg).congr (fun _ => iff_of_true (fun t => t) h)
  exact (D.no A).congr fun _ => iff_of_false id h

theorem select_marks (s : Setting M) (w : N M) (i : M.obj)
    (P test : N M → Prop) (E : N M → N M → Prop) (equiv : Equivalence E)
    (dp : TestCode P) (dt : TestCode test)
    (de : ∀ {Γ : Type u} {A : Ctx M Γ} {m n : Γ → N M}, Num A m → Num A n →
      D A (fun t => E (m t) (n t))) :
    ∃ L B, (∀ x, x < lo L → P (look L x)) ∧
      (∀ x y, x < lo L → y < lo L → x ≠ y → ¬ E (look L x) (look L y)) ∧
      ∀ m, Mark s w i m → P m → ∃ x, x < lo L ∧ E m (look L x) ∧
        (IU823FO.bool (look B x) = 1 ↔ test (look L x)) := by
  let valid := fun m => Mark s w i m ∧ P m
  have dv : TestCode valid := fun m => (markCode s i (Num.const w) m).and (dp m)
  let keep := fun m => valid m ∧ ∀ n : N M, n < m → ¬ (valid n ∧ E m n)
  have dk : TestCode keep := by
    intro Γ A m dm
    refine (dv dm).and ?_
    apply D.allN
    let n := Num.norm (V.last A)
    exact (n.lt dm.up).imp (((dv n).and (de dm.up n)).neg)
  let L := positions keep (S w)
  let f := fun x : N M => if test (look L x) then (1 : N M) else 0
  have inside : Inside f :=
    graph_exists (Num.cond (dt ((Num.const L).look (Num.norm (V.root M)))) (Num.const 1) (Num.const 0))
  have kept (x : N M) (lt : x < lo L) : keep (look L x) :=
    ((member_positions dk (S w) _).mp ⟨x,lt,rfl⟩).2
  refine ⟨L,tab (lo L) f,fun x hx => (kept x hx).1.2,?_,?_⟩
  · intro x y hx hy ne eq
    have u := kept x hx
    have v := kept y hy
    apply ne
    apply Hidden.position_inj dk (S w) hx hy
    exact anti ((total _ _).resolve_right (fun e => u.2 _ e ⟨v.1,eq⟩))
      ((total _ _).resolve_right (fun e => v.2 _ e ⟨u.1,equiv.symm eq⟩))
  intro m mk pm
  obtain ⟨n,⟨vn,mn⟩,first⟩ := Machine.least (P:=fun n => valid n ∧ E m n)
    ((dv (Num.norm (V.root M))).and (de (Num.const m) (Num.norm (V.root M)))) ⟨m,⟨mk,pm⟩,equiv.refl m⟩
  have yes : keep n :=
    ⟨vn,fun r lt ⟨vr,nr⟩ => first r lt ⟨vr,equiv.trans mn nr⟩⟩
  obtain ⟨x,hx,read⟩ := (member_positions dk (S w) _).mpr ⟨ltS.mpr (marked_le vn.1),yes⟩
  change look L x = n at read
  refine ⟨x,hx,read.symm ▸ mn,?_⟩
  rw [look_tab inside hx]
  by_cases q : test (look L x)
  · simp [f,q,IU823FO.bool,nz]
  simp [f,q,IU823FO.bool,nz.symm]

theorem linkCode (Y i : M.obj) {m n : Γ → N M} (dm : Num A m) (dn : Num A n) :
    D A (fun t => LinkBit Y i (m t).v (n t).v) := by
  apply D.ex
  exact (rel_code' (V.const Y) (V.const i) dm.v.up (V.last A)).and (dn.v.up.mem (V.last A))

theorem filterGroup (e : M.obj) {m n : Γ → N M} (dm : Num A m) (dn : Num A n) :
    D A (fun t => InGroup e (m t).v (n t).v) := by
  apply D.ex
  exact (val_code' (V.const e) dm.v.up (V.last A)).and (val_code' (V.const e) dn.v.up (V.last A))

theorem filtered_targets (s : Setting M) (w l : N M) (k i j c e p q Y : M.obj)
    (common needUp : Prop) (test : MemberPair p p q q l.v l.v ↔ common)
    (ex : ExtraBits Y j p q e) (em : IU4103.maps e M.omega M.omega) :
    ∃ low up downBits upBits : N M,
      (∀ x, x < lo low → Incident c (look low x).v) ∧
      (∀ x y, x < lo low → y < lo low → x ≠ y → look low x ≠ look low y) ∧
      (∀ x, x < lo up → M.mem j s.P.a ∧ needUp) ∧
      (∀ x y, x < lo up → y < lo up → x ≠ y →
        look up x ≠ look up y ∧ (common → ¬ InGroup e (look up x).v (look up y).v)) ∧
      ∀ (A : M.obj) (n : N M), MovedBits A i j low up downBits upBits n →
        ExtraBits A j p q e → (MemberPair p p q q n.v n.v ↔ common) →
        (∀ x, Mark s w k x → Incident c x.v → (LinkBit A i n.v x.v ↔ LinkBit Y i l.v x.v)) ∧
        ∀ x, Mark s w j x → M.mem j s.P.a → needUp → (LinkBit A j x.v n.v ↔ LinkBit Y j x.v l.v) := by
  have di : TestCode (fun x : N M => Incident c x.v) := by
    intro Γ A x dx
    apply D.ex
    exact val_code' (V.const c) (V.last A) dx.v.up
  obtain ⟨L,B,inc,distinct,get⟩ := select_marks s w k (fun x => Incident c x.v)
    (fun x => LinkBit Y i l.v x.v) Eq ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
    di (fun dx => linkCode Y i (Num.const l) dx) (fun dx dy => dx.eq dy)
  let E := fun m n : N M => m = n ∨ (common ∧ InGroup e m.v n.v)
  have equiv : Equivalence E := by
    refine ⟨fun _ => Or.inl rfl,?_,?_⟩
    · rintro x y (rfl|⟨hc,u,xu,yu⟩)
      · exact Or.inl rfl
      exact Or.inr ⟨hc,u,yu,xu⟩
    rintro x y z (rfl|⟨hc,u,xu,yu⟩) b
    · exact b
    rcases b with rfl|⟨_,v,yv,zv⟩
    · exact Or.inr ⟨hc,u,xu,yu⟩
    exact Or.inr ⟨hc,u,xu,(IU4103.unique em yv yu) ▸ zv⟩
  obtain ⟨U,C,valid,sep,hit⟩ := select_marks s w j (fun _ => M.mem j s.P.a ∧ needUp)
    (fun x => LinkBit Y j x.v l.v) E equiv
    (fun _ => filterConstant _) (fun dx => linkCode Y j dx (Num.const l))
    (fun dx dy => (dx.eq dy).or ((filterConstant common).and (filterGroup e dx dy)))
  refine ⟨L,U,B,C,inc,distinct,valid,?_,?_⟩
  · intro x y hx hy ne
    exact ⟨fun eq => sep x y hx hy ne (.inl eq),fun hc eq => sep x y hx hy ne (.inr ⟨hc,eq⟩)⟩
  intro A n bits ax match'
  constructor
  · intro x mk vis
    obtain ⟨y,hy,eq,ok⟩ := get x mk vis
    rw [eq]
    exact (bits.1 y hy).trans ok
  intro x mk ja need
  obtain ⟨y,hy,eq,ok⟩ := hit x mk ⟨ja,need⟩
  have mid := (bits.2 y hy).trans ok
  rcases eq with eq|⟨hc,grp⟩
  · rw [eq]
    exact mid
  exact (ax _ _ _ grp (match'.mpr hc)).trans (mid.trans (ex _ _ _ grp (test.mpr hc)).symm)

#print axioms select_marks
#print axioms filtered_targets
end IU4102Physical
