import SharpActualEMTailSelectors
import SharpActualEMRelativeGood
import SharpActualEMJointPoints
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ : V.obj} {J P : V.obj → Prop}

/-- Cases still requiring a comparison. Off the original tail this
makes no new assertion. On the tail an assignment must use both the
moving name and a strictly later fixed name. Other coordinates may
come from arbitrary witness points. -/
def sharpEMRemaining (G : SharpEMDecoder V) (A : V.obj) (P J : V.obj → Prop) : Prop :=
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
            (∃ r, V.mem r V.omega ∧ V.app a r = V.app s k ∧ V.app b r = V.app t k) ∧
            ∃ h l, V.mem h V.omega ∧ V.mem l n ∧ V.mem k l ∧
              V.app a h = V.app s l ∧ V.app b h = V.app t l) →
          ∀ p d, V.mem p G.C → V.mem d G.C → V.atPair G.Bdy p d →
            ((∃ x, sharpEMLeastFailure V U O S d a x) ↔ ∃ y, sharpEMLeastFailure V U O S d b y)

theorem sharp_actual_em_residual (G : SharpEMDecoder V)
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) γ)
    (ord : ∀ i, P i → V.Ordinal i) :
    sharpEMNegativeTest G A P ↔ sharpEMRemaining G A P J := by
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
  obtain ⟨m,mw,see⟩ := sharp_actual_em_visible_later G ag tail jj f pc dc pd
  obtain ⟨⟨r,rm,hit⟩,h,l,hm,observed⟩ :=
    see P _ _ _ _ _ _ _ (ord _ pi.1) nw ls lt kn js jt down rest am bm mv fail
  exact ⟨⟨r,V.omega_ord.1 _ mw _ rm,hit⟩,h,l,V.omega_ord.1 _ mw _ hm,observed⟩
end IU13B2.Dyadic.InternalTree.Loom
