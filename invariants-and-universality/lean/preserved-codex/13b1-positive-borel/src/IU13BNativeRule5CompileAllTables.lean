import IU13BNativeRule5CompileAllAt
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5.Scope.Catalogue
variable {V : ZFCModel.{0}}

/-- Table over all pairs of rank and arity, and all upper assignments. -/
def Reads (V : ZFCModel.{0}) (δ U A : V.obj) (T : V.obj → V.obj → V.obj → Prop) :=
  ∀ τ q g, V.mem τ δ → V.mem q V.omega → V.Map g V.omega U →
    (V.atPair A (V.ordered τ q) g ↔ T τ q g)

theorem constant (V : ZFCModel.{0}) (δ U : V.obj) (P : Prop) :
    ∃ A, Reads V δ U A (fun _ _ _ => P) := by
  obtain ⟨Dom,d⟩ := V.cartesian δ V.omega
  obtain ⟨G,m⟩ := V.map_space V.omega U
  by_cases h : P
  · obtain ⟨A,a⟩ := V.cartesian Dom G
    exact ⟨A,fun τ q g td qw gm => ⟨fun _ => h,fun _ => (a _).mpr
      ⟨_,_,(d _).mpr ⟨τ,q,td,qw,rfl⟩,(m _).mpr gm,rfl⟩⟩⟩
  exact ⟨V.empty,fun _ _ _ _ _ _ => ⟨fun e => (V.laws.empty_spec _ e).elim,
    fun p => (h p).elim⟩⟩

theorem inside (V : ZFCModel.{0}) (δ U Low : V.obj) :
    ∃ A, Reads V δ U A (fun τ q h =>
      V.mem δ Low ∧ V.mem τ Low ∧ ∀ i, V.mem i q → V.mem (V.app h i) Low) := by
  obtain ⟨Dom,d⟩ := V.cartesian δ V.omega
  obtain ⟨G,m⟩ := V.map_space V.omega U
  obtain ⟨A,a⟩ := V.relate Dom G (push δ (V.env Low))
    (fun s => ∃ τ q, s 0 = V.ordered τ q ∧ V.mem (s 2) (s 3) ∧ V.mem τ (s 3) ∧
      ∀ i, V.mem i q → ∃ x, V.atPair (s 1) i x ∧ V.mem x (s 3)) (by sets16410)
  change V.Rel Dom G A (fun z g => ∃ τ q, z = V.ordered τ q ∧ V.mem δ Low ∧ V.mem τ Low ∧
      ∀ i, V.mem i q → ∃ x, V.atPair g i x ∧ V.mem x Low) at a
  refine ⟨A,fun τ q g td qw gm => ?_⟩
  rw [a.2 _ _ ((d _).mpr ⟨τ,q,td,qw,rfl⟩) ((m _).mpr gm)]
  constructor
  · rintro ⟨τ',q',e,dl,tl,c⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    refine ⟨dl,tl,fun i iq => ?_⟩
    obtain ⟨x,p,mx⟩ := c i iq
    rw [map_at gm p]
    exact mx
  exact fun ⟨dl,tl,c⟩ => ⟨_,_,rfl,dl,tl,fun i iq =>
    ⟨_,(gm.2 _ (V.omega_ord.1 _ qw _ iq)).2,c _ iq⟩⟩

private theorem sat (φ : Formula) (U : Nat) (r : Nat → Nat) :
    V.D (fun s => sharpClassSat V.mem (fun y => V.mem y (s U)) (s ∘ r) φ) := by
  refine ⟨sharpRelativize (.mem 0 1) U (sharpRename r φ),fun s => ?_⟩
  refine (sharp_relativize V.mem _ _ U s).trans ?_
  induction φ generalizing r s U with
  | eq _ _ | mem _ _ | bot => rfl
  | imp a b ia ib => exact imp_congr (ia _ _ _) (ib _ _ _)
  | all p ih =>
    change (∀ x, V.mem x (s U) → sharpClassSat V.mem (fun y => V.mem y (s U))
      (push x s) (sharpRename (push 0 (fun n => r n + 1)) p)) ↔ _
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    have e : push x s ∘ push 0 (fun n => r n + 1) = push x (s ∘ r) := by
      funext n
      cases n <;> rfl
    have w := ih (U+1) (push 0 (fun n => r n + 1)) (push x s)
    rw [← e]
    exact w

private def args (Ω Zero One Par Var Stamp t q τ PowerP Child Masks EncName namedδ δ : Nat) :
    Nat → Nat
  | 0 => Ω
  | 1 => Zero
  | 2 => One
  | 3 => Par
  | 4 => Var
  | 5 => Stamp
  | 6 => t
  | 7 => q
  | 8 => τ
  | 9 => PowerP
  | 10 => Child
  | 11 => Masks
  | 12 => EncName
  | 13 => namedδ
  | _ => δ

private def body (V : ZFCModel.{0}) (φ : Formula)
    (U Ω Zero One Par Var Stamp t q τ PowerP Child Masks EncName namedδ δ : V.obj) :=
  sharpClassSat V.mem (fun y => V.mem y U)
    (push Ω (push Zero (push One (push Par (push Var (push Stamp (push t (push q
      (push τ (push PowerP (push Child (push Masks (push EncName (push namedδ (V.env δ))))))))))))))) φ

private theorem dBody (φ : Formula)
    (U Ω Zero One Par Var Stamp t q τ PowerP Child Masks EncName namedδ δ : Nat) :
    V.D (fun s => body V φ (s U) (s Ω) (s Zero) (s One) (s Par) (s Var) (s Stamp)
      (s t) (s q) (s τ) (s PowerP) (s Child) (s Masks) (s EncName) (s namedδ) (s δ)) := by
  apply (sat φ U (args Ω Zero One Par Var Stamp t q τ PowerP Child Masks EncName namedδ δ)).congr
  intro s
  unfold body
  apply iff_of_eq
  congr 1
  funext n
  rcases n with (_|_|_|_|_|_|_|_|_|_|_|_|_|_|n) <;> rfl

/-- The move formula is relativized to the same U as the frozen evaluator.
The table is defined by separation even for nonstandard arities. -/
theorem stretch {U Par Var Stamp PowerP Child Masks EncName namedδ δ : V.obj}
    (tr : V.isTrans U) (du : V.mem δ U)
    (om : V.mem V.omega U) (pa : V.mem Par U) (vr : V.mem Var U)
    (st : V.mem Stamp U) (pw : V.mem PowerP U) (ch : V.mem Child U)
    (ma : V.mem Masks U) (en : V.mem EncName U) (nd : V.mem namedδ U) :
    ∃ A, Reads V δ U A (fun τ q h =>
      OriginalStretch V U Par Var Stamp q τ PowerP Child Masks EncName namedδ δ h) := by
  obtain ⟨φ,read⟩ := BoundMove_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14
  have sem (τ q t : V.obj) (td : V.mem τ δ) (qw : V.mem q V.omega) (tu : V.mem t U) :
      body V φ U V.omega V.empty V.one Par Var Stamp t q τ PowerP Child Masks EncName namedδ δ ↔
      BoundMove V U V.omega V.empty V.one Par Var Stamp t q τ PowerP Child Masks EncName namedδ δ := by
    unfold body
    apply read V U tr
    rintro (_|_|_|_|_|_|_|_|_|_|_|_|_|_|n)
    · exact om
    · exact tr _ om _ V.laws.infinity.1.1
    · exact tr _ om _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
    · exact pa
    · exact vr
    · exact st
    · exact tu
    · exact tr _ om _ qw
    · exact tr _ du _ td
    · exact pw
    · exact ch
    · exact ma
    · exact en
    · exact nd
    · exact du
  obtain ⟨Dom,d⟩ := V.cartesian δ V.omega
  obtain ⟨G,m⟩ := V.map_space V.omega U
  let params := push U (push V.omega (push V.empty (push V.one (push Par (push Var
    (push Stamp (push PowerP (push Child (push Masks (push EncName (push namedδ (V.env δ))))))))))))
  obtain ⟨A,a⟩ := V.relate Dom G params
    (fun s => ∃ τ q t, s 0 = V.ordered τ q ∧ V.mem t (s 2) ∧
      body V φ (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) t q τ (s 9) (s 10) (s 11) (s 12) (s 13) (s 14) ∧
      ∀ i, V.mem i q → ∃ x, V.atPair (s 1) i x ∧ Retained V (s 2) (s 8) (s 4) (s 5) t i x)
    (by
      apply D.some; apply D.some; apply D.some
      apply D.both (D.orderedEq _ _ _ _)
      apply D.both (D.atom _ _ _)
      apply D.both
      · apply dBody
      unfold Retained ScopedTaggedRead ScopedTaggedSlot
      sets16410)
  change V.Rel Dom G A (fun z g => ∃ τ q t, z = V.ordered τ q ∧ V.mem t U ∧
    body V φ U V.omega V.empty V.one Par Var Stamp t q τ PowerP Child Masks EncName namedδ δ ∧
    ∀ i, V.mem i q → ∃ x, V.atPair g i x ∧ Retained V U Stamp V.empty V.one t i x) at a
  refine ⟨A,fun τ q g td qw gm => ?_⟩
  rw [a.2 _ _ ((d _).mpr ⟨τ,q,td,qw,rfl⟩) ((m _).mpr gm)]
  constructor
  · rintro ⟨τ',q',t,e,tu,b,c⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    refine ⟨t,tu,fun i iq => ?_,(sem _ _ _ td qw tu).mp b⟩
    obtain ⟨x,p,mx⟩ := c i iq
    rw [map_at gm p]
    exact mx
  exact fun ⟨t,tu,c,b⟩ => ⟨_,_,t,rfl,tu,(sem _ _ _ td qw tu).mpr b,fun i iq =>
    ⟨_,(gm.2 _ (V.omega_ord.1 _ qw _ iq)).2,c _ iq⟩⟩
end IU13B1.RankClock.Rule5.Scope.Catalogue
