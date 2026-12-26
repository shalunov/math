import IU841GoodTape
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}


open IU842 (mass cyl)
variable {P p t A B D U H J : M}
variable {h : d.Inputs K}
variable {T Z V : M}

theorem actualBasis (h : d.Inputs K) (hl : d.fair L) : d.CodeBasis L K :=
  ⟨Data.internalApproximants h hl (tapeAnalysis h hl) (chooseCodes h.zf h.ad L)
     (epsilons h) (unitBound h hl),budgets h hl,split h,coordinate h hl⟩

theorem zeroOfNoHit (h : d.Inputs K) (hl : d.fair L) (la : d.finite A)
    (no : d.noHit L A) (hv : d.test L V)
    (eg : d.event g) (eq : ∀ x y, ap g x y ↔ E x d.C ∧ d.hit V x y) :
    d.row L A g d.O := by
  obtain ⟨b,f,ff,ef,vb⟩ := rows h hl A la g eg
  have ae : d.AE L (fun x => ap f x d.O) := by
    apply (no V hv).mono
    intro x xc e
    apply (ef _ _ xc).mpr
    have ge : ap g x = d.hit V x := funext fun y =>
      propext ((eq x y).trans (and_iff_right xc))
    rw [ge]
    exact e
  obtain ⟨a,fa⟩ := realize h vb.1
  have mb : matchCut d b a.val := (matchIff h).mpr ⟨vb.1,a.ok,fa⟩
  have az : a ≤ 0 := by
    apply valueLe h hl.1.1 vb mb
    intro n u v p q
    rw [pulseLayers hl p q ff h.zero (zeroLower h h.unitCode.1) ae]
    obtain ⟨_,_,fz⟩ := (matchIff h).mp (matchZero h)
    exact (fz n).1
  rw [le_antisymm az (Mass.nn _)] at mb
  obtain rfl := (matchBack h (matchZero h).2.1).unique mb (matchZero h)
  exact ⟨f,ff,ef,vb⟩

theorem simultaneousScore (h : d.Inputs K) (hl : d.fair L)
    (ha : d.AB L K T D Z) (avoid : d.Avoids L K D) :
    ∃ S a e, d.finite S ∧ below S K ∧ Data.restrictOff K S D ∧ d.noHit L S ∧
      ap S d.Y a ∧ ap K D e ∧ d.plus a e d.I ∧ d.Optimal L K T e := by
  have hk : d.finite K := h.prior.1
  have fin := finiteOps h
  obtain ⟨S,ls,res⟩ := fin.restrict K D hk ha.2.1
  have sk := hk.restrictBound (regularity h) res
  have no := Data.avoidsRestriction h (ideals h hl K hk) ls res avoid
  obtain ⟨a,_,sa⟩ := ls.val (subRefl d.Y)
  obtain ⟨e,ne,de⟩ := hk.val ha.2.1
  have sum := Data.massIdentity h ha.2.1 res sa de
  refine ⟨S,a,e,ls,sk,res,no,sa,de,sum,ha.1,?_,?_⟩
  · obtain ⟨G,hg,he⟩ := h.hitEvent T
    apply Data.scoreOfRow he
    apply constProb h hl K h.prior G hg e ne
    apply (Data.agreeMass h fin ha de).mono
    intro x xc a
    have eq : ap G x = d.hit T x := funext fun y =>
      propext ((he x y).trans (and_iff_right xc))
    rw [eq]
    exact a
  · intro V hv
    obtain ⟨G,hg,he⟩ := h.hitEvent V
    obtain ⟨v,rv⟩ := rows h hl K hk G hg
    have zero := zeroOfNoHit h hl ls no hv hg he
    obtain ⟨w,add,b⟩ := rowInterval h hl _ _ ls h.prior sk _ _ sa sum G hg _ _ zero rv
    have eq := plusUnique h add (plusZero h add.2.1)
    exact ⟨v,Data.scoreOfRow he rv,eq.symm ▸ b⟩

theorem commonTest (h : d.Inputs K) :
    ∃ L T D Z, d.fair L ∧ d.AB L K T D Z ∧ d.Avoids L K D ∧
      ∀ η, d.prob d.Y η → d.ac K η →
        d.AB L η T D Z ∧ d.Avoids L η D ∧
        ∃ S a e, d.finite S ∧ below S η ∧ Data.restrictOff η S D ∧ d.noHit L S ∧
          ap S d.Y a ∧ ap η D e ∧ d.plus a e d.I ∧ d.Optimal L η T e := by
  obtain ⟨L,hl⟩ := fair h
  obtain ⟨T,D,Z,_,_,ha,hav,all⟩ := Data.commonAndAvoidance h (tapeAnalysis h hl)
    ((actualBasis h hl).operations h)
  refine ⟨L,T,D,Z,hl,ha,hav,?_⟩
  intro η law ac
  obtain ⟨e,a⟩ := all η ac
  exact ⟨e,a,simultaneousScore {h with prior := law} hl e a⟩

theorem attainedQuota (h : d.Inputs K) :
    ∃ R m, d.largest K R ∧ ap R d.Y m ∧ d.quota K m := by
  obtain ⟨R,lr⟩ := comparison h K h.prior
  have hr : d.finite R := lr.1.1
  obtain ⟨m,_,rm⟩ := hr.val (subRefl d.Y)
  exact ⟨R,m,lr,rm,Data.capacityAttained h (regularity h) lr rm⟩
end
end IU841.Link
