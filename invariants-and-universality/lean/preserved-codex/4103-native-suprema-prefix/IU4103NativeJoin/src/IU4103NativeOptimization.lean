import IU4103NativeSuprema
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ R j U u' v d e S T A B D J K P t b : V}

/-- Appending the small-set cap preserves precisely the observations which
can reach t. The right side uses actual equality to the supremum at t. -/
theorem capCompressionAtSupremum (H : ZF V) (hw : omega w) (oa : ord a)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (ta : le t a) (lb : lastBase t b)
    (caps : capList w θ a A) (st : sub S θ) (smallS : ¬ canReach Q a θ R A t S) :
    ∃ B, capList w θ a B ∧ adds A B S b ∧
      ∀ U, canReach Q a θ R A t U ↔
        ∃ j, competing Q a θ R B t j ∧ sup j U t ∧ ordinalSupremum j U t := by
  have ot := ordLe oa ta
  have mo := IU4102.Native.towerRowMono H hw oa lad tw
  obtain ⟨B,capB,add⟩ := nextCaps H hw caps st (leTrans oa (.inl lb.1) ta)
  obtain ⟨M,sys⟩ := competingSet H Q a θ R A t
  have sm : small M t S := Classical.byContradiction fun no => smallS (notSmall H oa ot sys no)
  refine ⟨B,capB,add,?_⟩
  intro U
  constructor
  · intro h
    obtain ⟨j,g,p⟩ := truncate H oa ot ta mo (compression H oa ot ta mo lb sys sm add h)
    exact ⟨j,g,p,(supIsOrdinalSupremum H oa g.1.1).mp p⟩
  · rintro ⟨j,g,p,_⟩
    exact ⟨j,t,g.1,fun T c k => g.2.2 T c ((add T c).mpr (.inl k)),p,subId t⟩

/-- The native tower supplies monotonicity. One model graph F assigns
a minimizing vector to every finite cap list. No selection of a witness
for reachability is used in the construction of F. -/
theorem optimalCappedFamily (H : ZF V) (hw : omega w) (ad : AD w)
    (oa : ord a) (ac : emb (el a) (el w)) (lad : ladder w a L)
    (tw : tower w a L C E Q) (hr : rules R θ)
    (either : countablyManyNoMaxTargets w Q a R ∨ (emb (el θ) (el w) ∧ wellOrderable R)) :
    ∃ F, graph F (capList w θ a) (fun j => adm Q a θ R j) ∧
      ∀ A j, val F A j → obeysCaps A j ∧
        ∀ U, sub U θ → ∀ u d, sup j U u → tail u a d →
          ∀ k v e, adm Q a θ R k → obeysCaps A k → sup k U v → tail v a e → le d e := by
  have mo := IU4102.Native.towerRowMono H hw oa lad tw
  obtain ⟨M,good⟩ := optimalTable H hw oa ac tw mo hr (countableTargetsOfEither H hw ad hr either)
  have solvedEntry (A j : V) (hA : capList w θ a A) (h : entry w a θ M a A j) :
      solved Q a θ R A a j := by
    obtain ⟨k,s,p⟩ := good A hA
    exact ((p j).mp h).symm ▸ s
  obtain ⟨F,g,f⟩ := makeGraph (B:=fun j => adm Q a θ R j) H (capUniverse H w θ a)
    (entry w a θ M a) (ex (both (pairF 1 2 0) (entryF 3 4 5 6 4 2 0)))
    (push w (push a (push θ (fun _ => M))))
    (by intros; simp only [exS,andS,pairS,entryS,push])
    (fun A j hA k => (solvedEntry A j hA k).1.1) (by
      intro A hA
      obtain ⟨j,_,p⟩ := good A hA
      exact ⟨j,p⟩)
  refine ⟨F,g,?_⟩
  intro A j p
  obtain ⟨hA,h⟩ := (f A j).mp p
  have sj := solvedEntry _ _ hA h
  refine ⟨sj.1.2.2,?_⟩
  intro U hU u d su td k v e ak ck sv te
  obtain ⟨q,oq,ep,qv,tq⟩ := beforeCut H (ordSup oa ak.1 sv) te
  have qa := subTrans qv (subSup oa ak.1 sv)
  exact tailAntitone H (sj.2 q U oq qa ep hU ⟨k,v,ak,ck,sv,qv⟩ u su) td tq

/-- Both original alternatives, no additional tower input. All three
graphs j, J and D are in V. D(U) is exactly the least attainable cost. -/
theorem simultaneousOrdinalAttainment (H : ZF V) (hw : omega w) (ad : AD w)
    (oa : ord a) (ac : emb (el a) (el w)) (lad : ladder w a L)
    (tw : tower w a L C E Q) (hr : rules R θ)
    (either : countablyManyNoMaxTargets w Q a R ∨ (emb (el θ) (el w) ∧ wellOrderable R)) :
    ∃ j J D, adm Q a θ R j ∧ SupremumTables a θ j J D ∧
      ∀ U d, val D U d ↔ sub U θ ∧ cost Q a θ R U d ∧
        ∀ e, cost Q a θ R U e → le d e := by
  obtain ⟨F,g,k⟩ := optimalCappedFamily H hw ad oa ac lad tw hr either
  obtain ⟨z,zw,empty⟩ := hw.1.1
  obtain ⟨j,fj⟩ := total g (emptyCaps empty zw)
  have aj := (typed g fj).2
  obtain ⟨J,D,tables⟩ := supremumTablesExist H oa aj.1
  have least {U d : V} (p : val D U d) :
      sub U θ ∧ cost Q a θ R U d ∧ ∀ e, cost Q a θ R U e → le d e := by
    have hU := (typed tables.tails p).1
    obtain ⟨u,v⟩ := total tables.cuts hU
    have su := ((tables.cutValue U u).mp v).2
    have td := (tables.tailValue _ _ _ v).mp p
    refine ⟨hU,⟨j,u,aj,su,td⟩,?_⟩
    rintro e ⟨l,x,al,sx,te⟩
    have free : obeysCaps z l := by
      rintro _ _ ⟨b,bz,_⟩
      exact (empty b bz).elim
    exact (k z j fj).2 U hU u d su td l x e al free sx te
  refine ⟨j,J,D,aj,tables,fun U d => ⟨least,?_⟩⟩
  rintro ⟨hU,c,m⟩
  obtain ⟨e,v⟩ := total tables.tails hU
  have h := least v
  exact antisymm H (h.2.2 d c) (m e h.2.1) ▸ v
end IU4103
