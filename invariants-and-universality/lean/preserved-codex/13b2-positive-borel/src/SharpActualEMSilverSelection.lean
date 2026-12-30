import SharpActualEMObservedSelector
import SharpActualEMMarkedOmissions
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ : V.obj} {J P : V.obj → Prop}

/-- Exact outstanding tests. The selector guard applies only when the
cap and both exchanged names are on the given tail. Then a discrepancy
requires a changed occurrence and either an off-tail later occurrence or
an externally infinite collection of later names in a single internal
prefix. All internally finite lengths remain quantified. -/
def sharpEMOutstanding (G : SharpEMDecoder V) (A : V.obj) (P J : V.obj → Prop) : Prop :=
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
          (J j → J (V.app s k) → J (V.app t k) →
            ∃ m, V.mem m V.omega ∧
              (∃ r, V.mem r m ∧ V.app a r = V.app s k ∧ V.app b r = V.app t k) ∧
              ((∃ v, v ∈ sharpEMObserved V m n s t k a b ∧ ¬ J v) ∨
               (sharpEMObserved V m n s t k a b).Infinite)) →
          ∀ p d, V.mem p G.C → V.mem d G.C → V.atPair G.Bdy p d →
            ((∃ x, sharpEMLeastFailure V U O S d a x) ↔ ∃ y, sharpEMLeastFailure V U O S d b y)

theorem sharp_actual_em_outstanding (G : SharpEMDecoder V)
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) γ)
    (ord : ∀ i, P i → V.Ordinal i) :
    sharpEMNegativeTest G A P ↔ sharpEMOutstanding G A P J := by
  constructor
  · rintro ⟨cl,st⟩
    refine ⟨fun i j pi pj ij _ => cl _ _ pi pj ij,?_⟩
    intro j pj U O C E S f i pi n nw s t ls lt k kn down rest a b am bm mv _
    exact st _ pj _ _ _ _ _ f _ pi _ nw _ _ ls lt _ kn down rest _ _ am bm mv
  rintro ⟨cl,st⟩
  constructor
  · intro i j pi pj ij K W O Q C E S D F T f g
    by_cases both : J i ∧ J j
    · exact sharp_actual_em_tail_closed og ag tail G both.1 both.2 ij f g
    · exact cl _ _ pi pj ij both _ _ _ _ _ _ _ _ _ _ f g
  intro j pj U O C E S f i pi n nw s t ls lt k kn down rest a b am bm mv p d pc dc pd
  apply Classical.byContradiction
  intro fail
  apply fail
  refine st _ pj _ _ _ _ _ f _ pi _ nw _ _ ls lt _ kn down rest _ _ am bm mv ?_ p d pc dc pd
  intro jj js jt
  obtain ⟨m,mw,see⟩ := sharp_actual_em_visible_support G ag tail jj f pc dc pd
  exact ⟨m,mw,see P _ _ _ _ _ _ _ (ord _ pi.1) nw ls lt kn js jt down rest am bm mv fail⟩

theorem SharpEMCandidateFacts.outstanding {w : V.obj} (facts : SharpEMCandidateFacts V A γ w)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) γ)
    (G : SharpEMDecoder V) :
    sharpEMCheck V A w ↔ sharpEMOutstanding G A (sharpEMWordPoint V A w) J :=
  facts.check.trans ((facts.selectors_iff G).trans
    (sharp_actual_em_outstanding G facts.bound facts.mark tail (fun _ hi => (facts.points _ hi).1)))

variable {β B x α X R f T u : V.obj}

/-- The admissible inputs here are the exact receiver inputs. No assertion
is made that the outstanding comparison is true. -/
theorem sharp_actual_em_silver_selection (m : Marked V α X R β f B T u x)
    (hx : sharpLiteralConstructible V B x)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β) :
    ∃ A γ, ∃ (H : V.obj → Prop), V.Ordinal γ ∧ V.sub β γ ∧ V.sub A γ ∧
      (∀ i, H i → J i) ∧
      forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ ∧
      groundGood V A H ∧
      ∀ N, ∃ σ L Y y, let w := sharpEMWordWitness V γ σ σ L L
        let P := sharpEMWordPoint V A w
        ((sharpEMBoundedMark V x ∧ A = x ∧ y = w) ∨
         (¬ sharpEMBoundedMark V x ∧ A = B ∧ y = V.ordered B w ∧ sharpEMCodes V B x)) ∧
        SharpEMCandidateFacts V A γ w ∧
        (¬ V.AtMost Y N) ∧ (∀ i, V.mem i Y → H i ∧ P i) ∧
        (∀ G : SharpEMDecoder V, ∀ i j, H i → H j → V.mem i j → ∀ K W O Q C E S D F U,
          sharpEMCutFrame V A i K O C E S → sharpEMCutFrame V A j W Q D F U →
            sharpEMNegativeClosed G K W Q U) ∧
        ∀ G : SharpEMDecoder V, silverAt V sharpEMTheta x y ↔ sharpEMOutstanding G A P H := by
  obtain ⟨A,γ,H,og,bg,ag,hj,h,g,joint⟩ := sharp_actual_em_silver_joint m hx tail
  refine ⟨A,γ,H,og,bg,ag,hj,h,g,fun N => ?_⟩
  obtain ⟨σ,L,Y,y,cases,facts,large,each,cl,rest⟩ := joint N
  exact ⟨σ,L,Y,y,cases,facts,large,each,cl,fun G =>
    (rest G).trans ((facts.remaining h G).symm.trans (facts.outstanding h G))⟩

end IU13B2.Dyadic.InternalTree.Loom
