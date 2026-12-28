import IU13BNativeMSFrozenOriginalProgram
import IU13BNativeMSGroundPreparedPacket
import IU13BNativeMSActualLevyBankLift
import IU13BNativeMSMakeOriginalRankBank
import IU13BNativeMSNumericGroundReverse
import IU13BNativeNORInclusion

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU11121.Forcing IU11121.Extension
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

private def on_same_world (M : ZFCModel.{0}) : Inclusion M M :=
  ⟨fun x => x,fun _ _ h => h,fun _ _ => ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,rfl⟩ => h⟩⟩

theorem actual_prepared_original_sign_has_weak_complement
    {P₀ : Order M.toSets} (A : Presentation P₀) {G : Set M.obj} (g : Generic P₀ G)
    {κ U J V π θ Ω : M.obj} {predicate : M.obj → M.obj → Prop}
    (p : FrozenOriginalProgram M π κ predicate)
    (pkt : OriginalPreparedWeakPacket M κ J p.F p.d π (M.succ M.two) p.q p.tape p.H θ)
    (bound : ∀ s T, M.mem s pkt.keys → OrdPackFieldRead M .orderType (M.app pkt.ordPower s) T → M.sub T Ω)
    (grid : Grid M π) (mk : Measurable M κ) (ultra : Ultra M κ U)
    (normal : NormalMeasure M κ U) (ok : M.Ordinal κ) (wk : M.mem M.omega κ)
    (θord : M.Ordinal θ) (Ω0 : M.mem M.empty Ω)
    (sm : Small M κ A.carrier) (jm : M.Map J M.omega V)
    (start : M.app J M.empty = M.singleton (M.singleton M.empty))
    (step : ∀ n, M.mem n M.omega → ∃ X,
      (∀ t, M.mem t X ↔ M.Map t (M.succ n) κ) ∧
      FiniteSuccSpec M n U (M.app J n) X (M.app J (M.succ n)))
    (power : ∀ n, M.mem n M.omega → PowerScope M n κ (M.app J n) ∧
      CompleteOn M κ (M.app J n) ∧ LargePred M (M.app J n) (IncreasingWord M n) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t n κ) ∧ PowerFilter M X (M.app J n) ∧ PowerDecision M X (M.app J n)) :
    let E := extension A g
    let e : Inclusion M E := ⟨check A g,fun _ _ h => check_injective A g h,old_members A g⟩
    ∀ {U' J' V' : E.obj},
    Measurable E (e.j κ) → Ultra E (e.j κ) U' → NormalMeasure E (e.j κ) U' →
    E.Ordinal (e.j κ) → E.InfiniteCard (e.j κ) → E.mem E.omega (e.j κ) →
    E.Ordinal (e.j θ) → E.mem E.empty (e.j θ) → ¬E.AtMost (e.j θ) (e.j κ) →
    E.Map J' E.omega V' →
    E.app J' E.empty = E.singleton (E.singleton E.empty) →
    (∀ n, E.mem n E.omega → ∃ X, (∀ t, E.mem t X ↔ E.Map t (E.succ n) (e.j κ)) ∧
      FiniteSuccSpec E n U' (E.app J' n) X (E.app J' (E.succ n))) →
    (∀ n, E.mem n E.omega → PowerScope E n (e.j κ) (E.app J' n) ∧
      CompleteOn E (e.j κ) (E.app J' n) ∧ LargePred E (E.app J' n) (IncreasingWord E n) ∧
      ∃ X, (∀ t, E.mem t X ↔ E.Map t n (e.j κ)) ∧ PowerFilter E X (E.app J' n) ∧ PowerDecision E X (E.app J' n)) →
    (∀ n X, M.mem n M.omega → SupportStock M n κ X →
      NativeSupportLift e X (M.app J n) (E.app J' (e.j n))) →
    ∃ Idx Height Edge Tree, WeakPackedCode M π Idx Height Edge Ω Tree ∧
      (∀ l r, PackedGameBranch M Ω Tree l r → ¬NumericGame M π (M.succ M.two) p.q p.program l r) ∧
      ∀ l r, ¬NumericGame E (e.j π) (e.j (M.succ M.two)) (e.j p.q) (e.j p.program) l r →
        PackedGameBranch E (e.j Ω) (e.j Tree) l r := by
  intro E e U' J' V' mk' u' nor' ok' inf' wk' θord' θ0' unif' jm' start' step' power' coh
  have prow s (ss : M.mem s pkt.keys) :
      ∃ j X m, M.mem j M.omega ∧ SortedLabelStage M κ J j (M.app pkt.raw s) (M.app pkt.ord s)
        X (M.app pkt.yl s) m (M.app pkt.nu s) := by
    obtain ⟨pk,ar,br,yr,nr⟩ := pkt.actual _ ss
    rw [ar,br,yr,nr]
    exact (pkt.b.fields _ (pkt.keyMap.2 _ ss).1).2.2.2.2.2.2
  have sc s D (ss : M.mem s pkt.keys) (h : M.mem D (M.app pkt.nu s)) : M.sub D (M.app pkt.yl s) := by
    obtain ⟨_,_,_,yl,nl⟩ := pkt.actual _ ss
    exact yl.symm ▸ (pkt.b.fields _ (pkt.keyMap.2 _ ss).1).2.2.2.2.2.1 _ (nl ▸ h)
  have comp s (ss : M.mem s pkt.keys) : CompleteOn M κ (M.app pkt.nu s) := by
    rw [(pkt.actual _ ss).2.2.2.2]
    exact (pkt.b.fields _ (pkt.keyMap.2 _ ss).1).2.2.2.2.1
  obtain ⟨old,DP,DE,Proj,XHt,orig,keys,idx,key,Y,N,OP,raw,ord,ht,proj,edge,dom,fac⟩ :=
    actual_original_rank_bank_from_prepared pkt.b pkt.idxMap pkt.YMap pkt.NMap pkt.OPMap pkt.eligible pkt.rawRead
      (fun s h => ⟨(pkt.actual _ h).1,(pkt.actual _ h).2.2.2⟩)
      prow sc comp pkt.typed bound pkt.LoMap pkt.HiMap pkt.PMap pkt.FMap pkt.edgeRead pkt.edgeShape
  have on : M.Onto old.numeral M.omega old.keys := by simpa only [keys,idx] using pkt.onto
  have mapKey : M.Map old.rawKey old.keys old.orig.keys := by
    simpa only [orig,keys,key] using pkt.keyMap
  have ar : M.Map old.raw old.keys pkt.b.dr := by simpa only [raw,keys] using pkt.rawMap
  have br : M.Map old.ord old.keys pkt.b.db := by simpa only [ord,keys] using pkt.ordMap
  have iw : M.mem (M.succ M.two) M.omega :=
    M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1))
  have eid : E.mem (e.j (M.succ M.two)) E.omega := e.natural ▸ (e.mem _ _).mpr iw
  have eword := words_check e p.words
  have edm : E.Map (e.j p.d) (e.j p.F) E.omega := e.natural ▸ map_image e p.numbering
  have edi := inj_image e p.numbering p.distinct
  have eg := grid_up grid e
  have eq := pairing_image e p.pairing
  obtain ⟨new⟩ := actual_numeric_source_raw_bank (i := e.j (M.succ M.two)) (q := e.j p.q)
    (T := e.j p.tape) ok' wk' eword edm edi jm' power'
  have subPow n (nw : M.mem n M.omega) : PowerScope M n κ (M.app J n) ∧ ∃ X, SupportStock M n κ X ∧ PowerFilter M X (M.app J n) := by
    obtain ⟨sc,_,_,X,st,fi,_⟩ := power n nw
    exact ⟨sc,X,fun t => (st t).trans supportMap_iff.symm,fi⟩
  have ePow n (nw : E.mem n E.omega) : PowerScope E n (e.j κ) (E.app J' n) ∧
      ∃ X, SupportStock E n (e.j κ) X ∧ PowerFilter E X (E.app J' n) := by
    obtain ⟨sc,_,_,X,st,fi,_⟩ := power' n nw
    exact ⟨sc,X,fun t => (st t).trans supportMap_iff.symm,fi⟩
  obtain ⟨b,be⟩ := actual_small_forcing_frozen_weak_bank_lifts A g old ok wk θord sm mapKey ht ar br edge
    (fun j k jw kw r => (dom j k jw kw r).1) fac p.windows jm subPow p.words grid p.pairing
    jm' new eword (p.localExact E e) ePow coh
  refine ⟨old.numeral,old.height,old.edge,old.tree,old.code,?_,?_⟩
  · intro l r w
    exact actual_original_weak_tree_branch_excludes_numeric_game old on ht proj edge dom fac
      mk ultra normal jm start step power p.words p.numbering p.distinct grid iw p.pairing p.book p.root
      (fun a c ar cm => p.numeric M (on_same_world M) a c ar cm false)
      p.table p.windows p.localOld w
  · intro l r no
    rw [←be]
    exact actual_original_game_failure_projects_weak_tree mk' u' nor' ok' inf' wk' θord' θ0'
      (e.zero ▸ (e.mem _ _).mpr Ω0) unif' jm' start' step' power' eword edm edi eg eid eq
      (codebook_image e p.book) ((e.mem _ _).mpr p.root)
      (fun a c ar cm => p.numeric E e a c ar cm false)
      (actual_old_support_table_reads_all_finite_prefixes p.book p.table E e)
      (e.natural ▸ map_image e p.windows) (p.localExact E e) b no

end IU13B1.NativeProjection
