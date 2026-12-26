import GroupUniversality

/-! The singleton history argument in the last paragraph of
`uni:mbg:spectrum` (Boundary-of-Universality.tex, lines 3808–3815).
The length of the rows is δ⁺, while the history has budget 2^δ. -/

namespace InvariantsUniversality.ModelHistory

open FirstOrder FirstOrder.Language Set Function Cardinal FamilyLeftCompletion
open scoped FirstOrder Cardinal
universe u

/-- The complete types on each prefix use at most δ formulas.
There are at most 2^δ names in all δ⁺ stages combined. -/
private theorem successorNames {δ : Cardinal.{u}} (hδ : ℵ₀ ≤ δ)
    {L : Language.{u,u}} (hL : L.card < Order.succ δ) :
    #(SingletonName L (Order.succ δ).ord.ToType) ≤ 2 ^ δ := by
  have hs := hδ.trans_lt (Order.lt_succ δ)
  refine cardinal_sigma_bound (fun i : (Order.succ δ).ord.ToType =>
    Set (L.Formula (Iic i))) (hδ.trans (cantor δ).le)
    ((mk_ord_toType _).trans_le (Order.succ_le_iff.mpr (cantor δ))) ?_
  intro i
  rw [Cardinal.mk_set]
  apply power_le_power_left two_ne_zero
  exact Order.lt_succ_iff.mp ((card_formulas_le _).trans_lt (max_lt_iff.mpr
    ⟨hs, Cardinal.add_lt_of_lt hs.le (card_Iic_ord_lt hs i) hL⟩))

/-- Apply the published shared-name amalgamation to *all* rows in one
structure A. A row may repeat entries, so shorter guests need no padding
of their group operations. -/
private theorem packSuccessorRows {δ : Cardinal.{u}} (hδ : ℵ₀ ≤ δ)
    {L : Language.{u,u}} (hL : L.card < Order.succ δ)
    (A : Type u) [L.Structure A] [Nonempty A] :
    ∃ N : (L.completeTheory A).ModelType.{u,u,u}, #N ≤ 2 ^ δ ∧
      ∀ r : (Order.succ δ).ord.ToType → A, ∃ v : (Order.succ δ).ord.ToType → N,
        ∀ {n : ℕ} (φ : L.Formula (Fin n)) (a : Fin n → (Order.succ δ).ord.ToType),
          φ.Realize (v ∘ a) ↔ φ.Realize (r ∘ a) := by
  let W := (Order.succ δ).ord.ToType
  let M (_ : W → A) := Theory.ModelType.of (L.completeTheory A) A
  let val (r : W → A) : W → M r := r
  let F := singletonFamily M val
  obtain ⟨N,hN⟩ := F.smallHistoryModel (singleton_amalgamates M val)
    (2 ^ δ) (hδ.trans (cantor δ).le)
    ((Order.lt_succ_iff.mp hL).trans (cantor δ).le) (successorNames hδ hL)
  let D := SingletonName L W
  let N' : (L.completeTheory A).ModelType.{u,u,u} :=
    (N.subtheoryModel (show F.baseTheory ⊆ F.historyTheory from subset_union_left)).reduct
      (L.lhomWithConstants D)
  refine ⟨N',hN,fun r => ⟨fun i => (L.con (singletonName M val r i) : N), ?_⟩⟩
  intro n φ a
  exact Singleton_preserves_formula M val N r φ a

/-- Cayley's action extended by fixed points to the prescribed carrier. -/
private theorem cayleyOn {K : Cardinal.{u}} {S : Type u} [Group S] (hS : #S ≤ K) :
    ∃ i : S →* PointPerm K.out, Injective i := by
  obtain ⟨b⟩ := (Cardinal.le_def _ _).mp (hS.trans_eq (mk_out K).symm)
  let i := (extendPointPerm b).comp (MulAction.toPermHom S S)
  have eval (x : S) : readPerm (i x) (b 1) = (show PointDiscrete K.out from b x) := by
    refine (extendPointPerm_at b ((MulAction.toPermHom S S) x) 1).trans ?_
    change b (x * 1) = b x
    rw [mul_one]
  refine ⟨i,fun x y h => b.injective ?_⟩
  exact (eval x).symm.trans ((congrArg (fun p => readPerm p (b 1)) h).trans (eval y))

/-- Pack groups on at most δ⁺ points using the ordinary group language
(the index set for extra predicates is empty). -/
theorem successorGuestHost {δ : Cardinal.{u}} (hδ : ℵ₀ ≤ δ) :
    ∃ (H : Type u) (inst : Group H), letI := inst
      #H ≤ 2 ^ δ ∧ ∀ (S : Type u) [Group S], #S ≤ Order.succ δ →
        ∃ f : S →* H, Injective f := by
  classical
  let A := PointPerm ((2 : Cardinal) ^ δ).out
  let I := PEmpty.{u+1}
  let L := BallLanguage I
  let P : I → ℚ → A → Prop := fun _ _ _ => False
  let _ : L.Structure A := ballStructure P
  have hs := hδ.trans_lt (Order.lt_succ δ)
  have hL : L.card < Order.succ δ := ballLanguage_card_lt hs (mk_le_aleph0.trans_lt hs)
  obtain ⟨N,hN,hrows⟩ := packSuccessorRows hδ hL A
  let _ : Group N := groupOfBallModel P (inferInstance : N ⊨ L.completeTheory A)
  refine ⟨N,inferInstance,hN,?_⟩
  intro S _ hS
  obtain ⟨i,hi⟩ := cayleyOn (hS.trans (Order.succ_le_iff.mpr (cantor δ)))
  obtain ⟨b⟩ := (Cardinal.le_def _ _).mp (hS.trans_eq (mk_ord_toType _).symm)
  let r := i ∘ invFun b
  have hr (x : S) : r (b x) = i x := congrArg i (leftInverse_invFun b.injective x)
  obtain ⟨v,hv⟩ := hrows r
  let f := v ∘ b
  have hf : Injective f := by
    intro x y h
    have hxy := hv ((Term.var 0 : L.Term (Fin 2)).equal (.var 1)) ![b x,b y]
    simp only [Formula.realize_equal,Term.realize_var] at hxy
    exact hi ((hr x).symm.trans ((hxy.mp h).trans (hr y)))
  have hmul (x y : S) : f (x*y) = f x * f y := by
    let w (j : Fin 3) : L.Term (Fin 3) := Term.var j
    have hxy := hv ((w 2).equal (groupMulTerm (w 0) (w 1))) ![b x,b y,b (x*y)]
    simp only [Formula.realize_equal, w, Term.realize_var, realize_groupMulTerm] at hxy
    apply hxy.mpr
    change r (b (x*y)) = r (b x) * r (b y)
    rw [hr,hr,hr,map_mul]
  exact ⟨MonoidHom.mk' f hmul,hf⟩

/-- The δ = ℵ₀ case in the extension, before a direct factor enlarges
the host to exactly K. -/
theorem cohenSmallHost {K : Cardinal.{u}} (hK : K = 2 ^ ℵ₀) :
    ∃ (H : Type u) (inst : Group H), letI := inst
      #H ≤ K ∧ ∀ (S : Type u) [Group S], #S ≤ ℵ₁ →
        ∃ f : S →* H, Injective f := by
  rw [hK, ← Cardinal.succ_aleph0]
  exact successorGuestHost le_rfl

end InvariantsUniversality.ModelHistory

#print axioms InvariantsUniversality.ModelHistory.successorGuestHost
#print axioms InvariantsUniversality.ModelHistory.cohenSmallHost
