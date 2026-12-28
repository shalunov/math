import IU4101GroundAligned
set_option autoImplicit false
set_option relaxedAutoImplicit false
open IU16410 IU823FO IU4101Fusion IU4101ChartLift IU4101DictionaryInitial IU4101ProductRows
open IU4101Chart IU4101ActualRelative IU222FO.ActualRelative IU4102.Native
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU4101CodedForce.Ground
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
variable {a L C E Q F T U D₀ D₁ i j u v X Y : M.obj} {x y : N M}

theorem agreement_step (H : IU4102.ZF M.obj) (oa : IU4102.ord a)
    (tw : IU4102.tower M.omega a L C E Q) (lad : IU4102.ladder M.omega a L)
    (slots : ∀ i, M.mem i a → IU4102.lim i → ∀ k, LadderDomain L i k ↔ M.mem k M.omega)
    (rf : RowRecursion a L C F) (mt : Moves T) (mu : Moves U)
    (rules : HitRules M.omega a L (addresses M) T U X Y D₀ D₁)
    (ia : M.mem i a)
    (prior : ∀ j, M.mem j i → Agreement C E F T U X Y D₀ D₁ j) :
    Agreement C E F T U X Y D₀ D₁ i := by
  intro x y u v left right
  rw [IU4101.relSame H tw (.inl ia),and_iff_right left.1,and_iff_right right.1]
  by_cases z : IU4102.void i
  · rw [rules.zero i x.v y.v ia x.ok y.ok z]
    refine Iff.trans ?_ (aligned_zero rf ia left right)
    constructor
    · rintro (⟨_,e⟩|⟨j,s,_⟩|⟨li,_⟩)
      · exact e
      · exact (z j (IU4103.succMem s)).elim
      · exact (li.1 z).elim
    · exact fun e => Or.inl ⟨z,e⟩
  have gu := ((nonzero_row H tw lad (.inl ia) z (slots i ia) u).mp left.1).1
  have gv := ((nonzero_row H tw lad (.inl ia) z (slots i ia) v).mp right.1).1
  by_cases sc : ∃ j, IU4102.succ j i
  · obtain ⟨j,s⟩ := sc
    have ji := IU4103.succMem s
    have sym := (IU4101.towerEquiv H tw lad oa (.inl (oa.1 i ia j ji))).2.1
    have eq (n m : N M) : IU4102.rel E j (read M u n.v) (read M v m.v) ↔
        HitCommon X Y D₀ D₁ j (descend x n).v (descend y m).v :=
      prior j ji _ _ _ _ (Aligned.child H oa tw lad slots rf ia z mt left n ji
        (childRank_succ H s n)) (Aligned.child H oa tw lad slots rf ia z mu right m ji
        (childRank_succ H s m))
    have f := aligned_hit (S := HitCommon X Y D₀ D₁ j) gu gv eq
    have g := aligned_hit (S := fun v' u' => HitCommon X Y D₀ D₁ j u' v')
      (E := E) (j := j) (x := y) (y := x) gv gu
      (fun m n => Iff.trans ⟨sym _ _,sym _ _⟩ (eq n m))
    rw [rules.step i x.v y.v j ia x.ok y.ok s,← f,← g]
    constructor
    · rintro (⟨z',_⟩|⟨k,t,h⟩|⟨li,_⟩)
      · exact (z z').elim
      · exact IU4101.succUniq H t s ▸ h
      · exact (li.2 ⟨j,s⟩).elim
    · exact fun h => Or.inr (Or.inl ⟨j,s,h⟩)
  have il : IU4102.lim i := ⟨z,sc⟩
  have child := (addresses_spec M).2
  have point (n : N M) (j : M.obj) (nj : IU4102.rel L i n.v j) :
      IU4102.rel E j (read M u n.v) (read M v n.v) ↔
        HitCommon X Y D₀ D₁ j (descend x n).v (descend y n).v := by
    have ji := ladderRankBelow lad nj
    have jn := ladderRankUnique lad (childRank_limit lad il (slots i ia il) n).1 nj
    exact prior j ji _ _ _ _ (Aligned.child H oa tw lad slots rf ia z mt left n ji jn)
      (Aligned.child H oa tw lad slots rf ia z mu right n ji jn)
  rw [rules.limit i x.v y.v ia x.ok y.ok il]
  constructor
  · rintro (⟨z',_⟩|⟨k,s,_⟩|⟨_,h⟩)
    · exact (z z').elim
    · exact (sc ⟨k,s⟩).elim
    · intro n j u' v' nj nu nv
      let n' : N M := ⟨n,(slots i ia il n).mp ⟨j,nj⟩⟩
      rw [(child x n' u').mp nu,(child y n' v').mp nv]
      exact (point n' j nj).mp (h n j _ _ nj (legal_read_old gu n'.ok) (legal_read_old gv n'.ok))
  · intro h
    refine Or.inr (Or.inr ⟨il,fun n j u' v' nj nu nv => ?_⟩)
    let n' : N M := ⟨n,(slots i ia il n).mp ⟨j,nj⟩⟩
    have m := (point n' j nj).mpr
      (h n j _ _ nj ((child x n' _).mpr rfl) ((child y n' _).mpr rfl))
    exact (show read M u n'.v = u' from read_old gu nu) ▸
      (show read M v n'.v = v' from read_old gv nv) ▸ m

/-- Internal Foundation on a definable set of ranks transfers the two
independent realizations all the way to the actual FS row relation. -/
theorem agreement (H : IU4102.ZF M.obj) (oa : IU4102.ord a)
    (tw : IU4102.tower M.omega a L C E Q) (lad : IU4102.ladder M.omega a L)
    (slots : ∀ i, M.mem i a → IU4102.lim i → ∀ k, LadderDomain L i k ↔ M.mem k M.omega)
    (rf : RowRecursion a L C F) (mt : Moves T) (mu : Moves U)
    (rules : HitRules M.omega a L (addresses M) T U X Y D₀ D₁) :
    ∀ i, M.mem i a → Agreement C E F T U X Y D₀ D₁ i := by
  obtain ⟨Bad,hBad⟩ := sep a (agreement_code C E F T U X Y D₀ D₁ (V.root M)).neg
  intro i ia
  apply Classical.byContradiction
  intro f
  obtain ⟨k,kBad,min⟩ := H.2.1 Bad (fun e => e i ((hBad i).mpr ⟨ia,f⟩))
  obtain ⟨ka,no⟩ := (hBad k).mp kBad
  apply no
  exact agreement_step H oa tw lad slots rf mt mu rules ka fun j jk =>
    Classical.byContradiction (fun bad => min j jk ((hBad j).mpr ⟨oa.1 k ka j jk,bad⟩))


section Presentation
variable {p : Real M} {b c B A₀ L₀ O g : M.obj}
variable (s : Setting M) (P : PresentationIn s p b c B A₀ L₀ O)

/-- The realized input, its Borel evaluation, and the positive truth
matrix are all read along the same directed filter. -/
def Trace (D G F R x : (inner p).obj) : Prop :=
  DirectedFilter D G F ∧ ∃ S, IU4101.Eval (inner p).omega P.B P.edges P.labels x S ∧
    ∀ n, (inner p).mem n S ↔ (inner p).mem n (inner p).omega ∧
      ∃ q, (inner p).mem q F ∧ IU4102.val R n q

variable {d R D G F₀ A x₀ y₀ D' G' F₁ A' x₁ y₁ X₀ X₁ : (inner p).obj}

theorem Trace.aligned
    (inside : ReductionIn s P (g := g) d R)
    {K : (inner p).obj} (tests : ∀ y, IU4102.row P.H.C P.c₀ y → ∀ k : N (inner p),
      IU4102.row P.U k.v y ↔ IU4101Dictionary.Canonical k ∧ IU4101Cantor.Fits (chartReal K P.c₀ y) k)
    (h : Trace s P D G F₀ A x₀) (v : IU4102.val d x₀ y₀) :
    Aligned P.H.C K (observations D P.outputs A) F₀ P.c₀ (origin (inner p)) y₀ := by
  obtain ⟨fil,S,ev,hit⟩ := h
  refine ⟨(IU4103.typed inside.1.1 v).2,fun n => ?_⟩
  have t := read_output s P inside tests fil ev hit v (origin (inner p)) n
  rwa [locate_origin] at t

theorem realized_output_iff (chart : FixedTarget s c B)
    (inside : ReductionIn s P (g := g) d R)
    (left : Trace s P D G F₀ A x₀) (right : Trace s P D' G' F₁ A' x₁)
    (rules : HitRules (inner p).omega P.H.a P.H.L (addresses (inner p))
      (observations D P.outputs A) (observations D' P.outputs A') X₀ X₁ F₀ F₁)
    (v : IU4102.val d x₀ y₀) (v' : IU4102.val d x₁ y₁) :
    IU4102.rel P.H.E P.c₀ y₀ y₁ ↔
      HitCommon X₀ X₁ F₀ F₁ P.c₀ (origin (inner p)).v (origin (inner p)).v := by
  obtain ⟨K,rf,tests⟩ := chart_tests s P chart
  have ca := IU4103.subOfLe P.H.ord P.level P.c₀ P.below
  exact agreement (inner_zf p) P.H.ord P.H.tower P.H.ladder (inner_slots s P.H) rf
    (observations_move (inner_zf p) D P.outputs A) (observations_move (inner_zf p) D' P.outputs A')
    rules P.c₀ ca _ _ _ _ (Trace.aligned s P inside tests left v)
      (Trace.aligned s P inside tests right v')

theorem realized_comparison (chart : FixedTarget s c B)
    (inside : ReductionIn s P (g := g) d R)
    (left : Trace s P D G F₀ A x₀) (right : Trace s P D' G' F₁ A' x₁)
    (rules : HitRules (inner p).omega P.H.a P.H.L (addresses (inner p))
      (observations D P.outputs A) (observations D' P.outputs A') X₀ X₁ F₀ F₁)
    (hx : (inner p).mem x₀ P.X) (hx' : (inner p).mem x₁ P.X) :
    IU4102.meet R P.b₀ x₀ x₁ ↔
      HitCommon X₀ X₁ F₀ F₁ P.c₀ (origin (inner p)).v (origin (inner p)).v := by
  obtain ⟨y,v⟩ := IU4103.total inside.1.1 hx
  obtain ⟨y',v'⟩ := IU4103.total inside.1.1 hx'
  exact (inside.2.1.2.2 x₀ x₁ y y' v v').trans
    (realized_output_iff s P chart inside left right rules v v')

end Presentation
end IU4101CodedForce.Ground

