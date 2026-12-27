import IU4102FreeLadder
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def ActiveLetter (X I b k x : V) : Prop :=
  ∃ n, succ n k ∧ SourceAt X I b n x

def activeLetterF (X I b k x : Nat) : F :=
  ex (both (succF 0 (k+1)) (sourceAtF (X+1) (I+1) (b+1) 0 (x+1)))

theorem activeLetterS (s : Nat → V) (X I b k x : Nat) :
    sat (activeLetterF X I b k x) s ↔
      ActiveLetter (s X) (s I) (s b) (s k) (s x) := by
  simp only [activeLetterF,ActiveLetter,exS,andS,succS,sourceAtS,push]

def BlankLetter (X I b k : V) : Prop :=
  ¬ ∃ x, ActiveLetter X I b k x

def blankLetterF (X I b k : Nat) : F :=
  .imp (ex (activeLetterF (X+1) (I+1) (b+1) (k+1) 0)) .bot

theorem blankLetterS (s : Nat → V) (X I b k : Nat) :
    sat (blankLetterF X I b k) s ↔
      BlankLetter (s X) (s I) (s b) (s k) := by
  simp only [blankLetterF,BlankLetter,sat,Not,exS,activeLetterS,push]

/-- A countable internal collection of actual descendants, with its
injective internal finite-walk numbering. Slot zero is always blank. -/
structure Letters (w d S C X I : V) : Prop where
  numbers : graph I (el X) (el w)
  distinct : inj I
  code : ∀ p b x, p ∈ X → pair p b x → le b d ∧ row C b x
  closed : ∀ p b x n c y, p ∈ X → pair p b x → CodeChild S b x n c y →
    ∃ q, q ∈ X ∧ pair q c y

theorem UnfoldedRecords.letters (H : ZF V)
    {w d S C E Q z f A U D X I T p : V} (rec : UnfoldedRecords w d S C E z f A U D X I T p)
    (hw : omega w) (hd : ord d) (lad : ladder w d S) (tw : tower w d S C E Q) :
    Letters w d S C X I := by
  have code (v b x : V) (vx : v ∈ X) (vb : pair v b x) : le b d ∧ row C b x := by
    obtain ⟨m,B,mB,vB⟩ := (rec.descendants v).mp vx
    obtain ⟨r,t,rd,ct,vr⟩ := (rec.domain v).mp ((typed rec.layer.1 mB).2 v vB)
    obtain ⟨e,e'⟩ := pairInj vr vb
    subst r; subst t
    exact ⟨rd,ct⟩
  refine ⟨rec.injection.1,rec.injection.2,code,?_⟩
  intro v b x n c y vx vb child
  obtain ⟨bd,cx⟩ := code v b x vx vb
  obtain ⟨cb,cy⟩ := codeChildTyped H lad tw bd cx child
  obtain ⟨q,qy⟩ := pairExists H c y
  exact ⟨q,(rec.descendants q).mpr (descendantChild hw rec.layer ((rec.descendants v).mp vx)
     ((rec.domain q).mpr ⟨c,y,.inl (subOfLe hd bd c cb),cy,qy⟩) ⟨b,x,c,y,n,vb,qy,child⟩),qy⟩

theorem blankZero {X I b z : V} (zz : void z) : BlankLetter X I b z :=
  fun ⟨_,n,s,_⟩ => zz n (succMem s)

theorem Letters.unique (H : ZF V) {w d S C X I b k x y : V}
    (a : Letters w d S C X I) (v : ActiveLetter X I b k x)
    (v' : ActiveLetter X I b k y) : x = y := by
  obtain ⟨n,s,p,_,px,pn⟩ := v
  obtain ⟨m,t,q,_,qy,qm⟩ := v'
  have e := succUniq H t s
  subst m
  have eq := a.distinct q p n qm pn
  subst q
  exact (pairInj px qy).2

theorem Letters.literal (H : ZF V) {w d S C X I b k l x : V}
    (a : Letters w d S C X I) (v : ActiveLetter X I b k x)
    (v' : ActiveLetter X I b l x) : k = l := by
  obtain ⟨n,s,p,_,px,pn⟩ := v
  obtain ⟨m,t,q,_,qx,qm⟩ := v'
  have eq := pairEq H qx px
  subst q
  have e := IU4103.unique a.numbers qm pn
  subst m
  exact succEq H s t

theorem Letters.letterCode {w d S C X I b k x : V} (a : Letters w d S C X I)
    (v : ActiveLetter X I b k x) : row C b x := by
  obtain ⟨_,_,p,px,pb,_⟩ := v
  exact (a.code p b x px pb).2

theorem Letters.slot {w d S C X I p b x : V} (a : Letters w d S C X I)
    (hw : omega w) (px : p ∈ X) (pb : pair p b x) :
    ∃ k, k ∈ w ∧ ActiveLetter X I b k x := by
  obtain ⟨n,pn⟩ := total a.numbers px
  obtain ⟨k,kw,nk⟩ := hw.1.2 n (typed a.numbers pn).2
  exact ⟨k,kw,n,nk,p,px,pb,pn⟩

theorem Letters.child {w d S C X I b k x n c y : V} (a : Letters w d S C X I)
    (hw : omega w) (v : ActiveLetter X I b k x) (child : CodeChild S b x n c y) :
    ∃ l, l ∈ w ∧ ActiveLetter X I c l y := by
  obtain ⟨_,_,p,px,pb,_⟩ := v
  obtain ⟨_,qx,qc⟩ := a.closed p b x n c y px pb child
  exact a.slot hw qx qc

end IU4102.Native
