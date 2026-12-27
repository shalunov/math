import IU846Distributivity

/-! Scalar multiplication is an operation on real codes, and is realized
on all internal events of a probability graph. The countable law follows
from cut membership along increasing unions in the original model. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU842 (NN Mass Q allY mass)
namespace IU846.Weight
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K N P W X S x y b a v m n : M}

def product (d : Data M) (x b y : M) :=
  ∃ X B Y, matchCut d x X ∧ matchCut d b B ∧ matchCut d y Y ∧ productCode d X B Y

def multiple (d : Data M) (N b W : M) :=
  d.finite W ∧ ∀ A x y, ap N A x → ap W A y → product d x b y

theorem productUnique (h : d.Inputs K) (p : product d x b y) (q : product d x b v) :
    y = v := by
  obtain ⟨X,B,Y,mx,mb,my,cy⟩ := p
  obtain ⟨X',B',V,mx',mb',mv,cv⟩ := q
  obtain rfl := (matchExists h ((matchIff h).mp mx).choose).unique mx mx'
  obtain rfl := (matchExists h ((matchIff h).mp mb).choose).unique mb mb'
  have eq := (zf842 h.zf).cutExt cy.1 cv.1
    (fun i j ij => (cy.2 i j ij).trans (cv.2 i j ij).symm)
  subst V
  exact (matchBack h cy.1).unique my mv

theorem scaledCutLaw (z : d.ZF) (lm : IU842.law d.z d.w (allY d.Y) m) (B : Money z) :
    ∃ n, IU842.law d.z d.w (allY d.Y) n ∧
      ∀ A, sub A d.Y → mass (zf842 z) n A = times (mass (zf842 z) m A) B := by
  have : Nonempty M := ⟨d.z⟩
  have f := zf842 z
  let R (A y : M) := ∃ x, IU842.G m A x ∧ productCode d x B.val y
  apply f.existsLaw d.Y R (by fm) (fun A => times (mass f m A) B)
  · intro A ay y
    constructor
    · rintro ⟨x,ax,code⟩
      rw [← f.valMass lm ax] at code
      exact (codeIff (mass f m A) B y).mp code
    · intro eq
      exact ⟨_,f.atMass lm ay,(codeIff (mass f m A) B y).mpr eq⟩
  · rw [f.massZero lm,timesZero]
  · intro A D U ay dy uy dis un
    rw [← f.massSplit lm ay dy uy dis un,timesAdd]
  · intro g A fg ua grow ay r ub
    apply f.compareCuts (times (mass f m A) B).ok r.ok
    intro p pa
    obtain ⟨t,pt,tb,q,qa,op⟩ := (readTimes _ _ _).mp pa
    obtain ⟨i,D,u,id,du,qu⟩ := (lm.2.2.2 _ _ _ fg ua (f.atMass lm ay) grow q).mp qa
    rw [← f.valMass lm du] at qu
    exact IU842.G.liftSub (ub i D id)
      ((readTimes _ _ _).mpr ⟨t,pt,tb,q,qu,op⟩)

theorem scaledLaw (h : d.Inputs K) (pn : d.prob d.Y N) (nb : d.num b) :
    ∃ W, multiple d N b W ∧ d.ac N W ∧ ap W d.Y b := by
  have f := zf842 h.zf
  have named := allNamed h.zf d.Y
  have F := f.fullField d.Y
  obtain ⟨m,cm⟩ := toCuts h named pn.1.1
  have pm := (cm.prob h F).mp pn
  obtain ⟨c,mb,_⟩ := matchExists h nb
  let B : Money h.zf := ⟨c,mb.2.1⟩
  obtain ⟨n,ln,ev⟩ := scaledCutLaw h.zf pm.1 B
  obtain ⟨W,cn⟩ := fromCuts h named ln.1
  refine ⟨W,⟨(cn.law h F).mpr ln,?_⟩,?_,?_⟩
  · intro A x y ax ay
    have ad := (apTyped cm.code.1 ax).1
    exact ⟨_,c,_,cutMassAt h cm pm.1 ax,mb,cutMassAt h cn ln ay,
      (codeIff (mass f m A) B _).mpr (congrArg Mass.val (ev A ad))⟩
  · intro A az
    have ad := (apTyped cm.code.1 az).1
    have mz : mass f m A = 0 := Mass.ext (f.valMass pm.1 (cm.forward h az (matchZero h)))
    have an := f.atMass ln ad
    rw [ev A ad,mz,timesZero] at an
    exact cn.backward h an (matchZero h)
  · have an := f.atMass ln (subRefl d.Y)
    rw [ev d.Y (subRefl d.Y),f.massOne pm,timesUnit] at an
    exact cn.backward h an mb

theorem addLaws (h : d.Inputs K) (lw : d.finite W) (lx : d.finite X) :
    ∃ S, d.finite S ∧ d.plusLaw W X S := by
  have f := zf842 h.zf
  have named := allNamed h.zf d.Y
  have F := f.fullField d.Y
  obtain ⟨m,cm⟩ := toCuts h named lw.1
  obtain ⟨n,cn⟩ := toCuts h named lx.1
  have lm := (cm.law h F).mp lw
  have ln := (cn.law h F).mp lx
  obtain ⟨s,ls,ev⟩ := f.sumLaw lm ln
  obtain ⟨S,cs⟩ := fromCuts h named ls.1
  exact ⟨S,(cs.law h F).mpr ls,plusLaws h cm cn cs lm ln ls (fun A ay => (ev A ay).symm)⟩

end IU846.Weight
