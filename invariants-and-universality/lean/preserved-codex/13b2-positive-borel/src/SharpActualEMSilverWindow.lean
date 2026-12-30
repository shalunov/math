import SharpActualEMWindowTests
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ : V.obj} {J P : V.obj → Prop}

variable {b d r L Y Z u F a w : V.obj}

/-- All cut tests with a point off the given tail are retained. In the
selector test, remove the assignments covered by the two internal blocks
and the finite-support cases proved for arbitrary tuples on the tail. -/
def sharpEMUncovered (G : SharpEMDecoder V) (A : V.obj) (P J : V.obj → Prop)
    (b₀ d₀ Y Z u : V.obj) : Prop :=
  (∀ i j, P i → P j → V.mem i j → ¬ (J i ∧ J j) → ∀ K W O Q C E S D F T,
    sharpEMCutFrame V A i K O C E S → sharpEMCutFrame V A j W Q D F T →
      sharpEMNegativeClosed G K W Q T) ∧
  ∀ j, P j → ∀ U O C E S, sharpEMCutFrame V A j U O C E S →
    ∀ i, P i ∧ V.mem i j → ∀ n, V.mem n V.omega → ∀ s t,
      sharpEMFrameLater V U (fun z => P z ∧ V.mem z j) i n s →
      sharpEMFrameLater V U (fun z => P z ∧ V.mem z j) i n t →
      ∀ k, V.mem k n → V.mem (V.app t k) (V.app s k) →
        (∀ h, V.mem h n → h ≠ k → V.app s h = V.app t h) →
        ∀ a b, V.Map a V.omega U → V.Map b V.omega U →
          (∀ h, V.mem h V.omega → sharpEMFrameVaries V A i n s t (V.app a h) (V.app b h)) →
          (¬ sharpEMWindowCovers V A J b₀ d₀ Y Z u j (V.app s k) (V.app t k) a b) →
          (J j → J (V.app s k) → J (V.app t k) →
            ∃ m, V.mem m V.omega ∧
              (∃ r, V.mem r m ∧ V.app a r = V.app s k ∧ V.app b r = V.app t k) ∧
              ((∃ v, v ∈ sharpEMObserved V m n s t k a b ∧ ¬ J v) ∨
               (sharpEMObserved V m n s t k a b).Infinite)) →
          ∀ p d, V.mem p G.C → V.mem d G.C → V.atPair G.Bdy p d →
            ((∃ x, sharpEMLeastFailure V U O S d a x) ↔ ∃ y, sharpEMLeastFailure V U O S d b y)

theorem SharpEMJointWindow.uncovered (win : SharpEMJointWindow V A P J b d r L Y Z u F a)
    (G : SharpEMDecoder V) :
    sharpEMOutstanding G A P J ↔ sharpEMUncovered G A P J b d Y Z u := by
  constructor
  · rintro ⟨cl,st⟩
    refine ⟨cl,?_⟩
    intro j pj U O C E S f i pi n nw s t ls lt k kn down rest g h gm hm mv _
    exact st _ pj _ _ _ _ _ f _ pi _ nw _ _ ls lt _ kn down rest _ _ gm hm mv
  rintro ⟨cl,st⟩
  refine ⟨cl,?_⟩
  intro j pj U O C E S f i pi n nw s t ls lt k kn down rest g h gm hm mv hard
  by_cases cover : sharpEMWindowCovers V A J b d Y Z u j (V.app s k) (V.app t k) g h
  · exact win.domain G f gm hm cover
  exact st _ pj _ _ _ _ _ f _ pi _ nw _ _ ls lt _ kn down rest _ _ gm hm mv cover hard

theorem SharpEMCandidateFacts.uncovered (facts : SharpEMCandidateFacts V A γ w)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) γ)
    (win : SharpEMJointWindow V A (sharpEMWordPoint V A w) J b d r L Y Z u F a)
    (G : SharpEMDecoder V) :
    sharpEMCheck V A w ↔ sharpEMUncovered G A (sharpEMWordPoint V A w) J b d Y Z u :=
  (facts.outstanding tail G).trans (win.uncovered G)

variable {β B x α X R f T v : V.obj}

/-- For the original receiver inputs, select the mark and its tail once.
The lower bound, the two lengths and the requested size come next. The
witness can depend on all four. The final equivalence keeps every
unresolved comparison explicit. -/
theorem sharp_actual_em_silver_window (m : Marked V α X R β f B T v x)
    (hx : sharpLiteralConstructible V B x)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β) :
    ∃ A γ, ∃ H : V.obj → Prop, V.Ordinal γ ∧ V.sub β γ ∧ V.sub A γ ∧
      (∀ i, H i → J i) ∧
      forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ ∧
      groundGood V A H ∧
      ∀ b d r L, V.Ordinal b → V.Ordinal d → V.Ordinal r →
        ∃ σ D Y Z u F a y,
          let w := sharpEMWordWitness V γ σ σ D D
          let P := sharpEMWordPoint V A w
          ((sharpEMBoundedMark V x ∧ A = x ∧ y = w) ∨
           (¬ sharpEMBoundedMark V x ∧ A = B ∧ y = V.ordered B w ∧ sharpEMCodes V B x)) ∧
          SharpEMCandidateFacts V A γ w ∧ SharpEMJointWindow V A P H b d r L Y Z u F a ∧
          ∀ G : SharpEMDecoder V, silverAt V sharpEMTheta x y ↔
            sharpEMUncovered G A P H b d Y Z u := by
  by_cases bx : sharpEMBoundedMark V x
  · obtain ⟨γ,og,bg,xg,h⟩ := sharp_actual_em_bounded_tail m hx tail bx
    refine ⟨x,γ,_,og,bg,xg,fun _ h => h.1,h,sharp_actual_em_tail_ground og xg h,?_⟩
    intro b d r L ob od or'
    obtain ⟨σ,D,Y,Z,u,F,a,facts,win⟩ := sharp_actual_em_joint_window og xg h ob od or' L
    let w := sharpEMWordWitness V γ σ σ D D
    exact ⟨σ,D,Y,Z,u,F,a,w,.inl ⟨bx,rfl,rfl⟩,facts,win,fun G =>
      (sharp_actual_em_silver_at V sharpEMValidator x w).trans
        ((sharp_actual_em_validator_bounded bx).trans (facts.uncovered h win G))⟩
  have ob := m.addresses.ord
  have bb := m.bounded
  refine ⟨B,β,J,ob,fun _ h => h,bb,fun _ h => h,tail,sharp_actual_em_tail_ground ob bb tail,?_⟩
  intro b d r L ob' od or'
  obtain ⟨σ,D,Y,Z,u,F,a,facts,win⟩ := sharp_actual_em_joint_window ob bb tail ob' od or' L
  let w := sharpEMWordWitness V β σ σ D D
  exact ⟨σ,D,Y,Z,u,F,a,V.ordered B w,.inr ⟨bx,rfl,rfl,sharp_actual_em_marked_codes m⟩,
    facts,win,fun G => (sharp_actual_em_silver_at V sharpEMValidator x (V.ordered B w)).trans
      ((sharp_actual_em_coded_iff bx m).trans (facts.uncovered tail win G))⟩

end IU13B2.Dyadic.InternalTree.Loom
