import IU4101Interval
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def Every (Q a b Z : V) := ∀ f, graph f (row Q a) (el Z) → Copies Q a b Z f

def Tests (Q a : V) := ∀ b, ¬ void b → le b a →
  (∃ t, Threshold a b t) ∧
  ∀ t, Threshold a b t → ∀ Z, Every Q a b Z ↔ ¬ emb (row Q t) (el Z)

theorem forcedFiber (H : ZF V) {w a L C E Q X B R P p b t Z : V}
    (hw : omega w) (tw : tower w a L C E Q) (lad : ladder w a L) (ha : ord a)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (W : Presentation w X B R a Q P p) (sim : Simultaneous w X B R a)
    (cutoff : Threshold a b t) (avoid : ¬ emb (row Q t) (el Z)) :
    Every Q a b Z := by
  intro f gf
  have dom := graphDomain H gf
  obtain ⟨j,ja,c⟩ := canonToCut H hw G W sim gf dom
  have inc := cutInTarget H G ha ja dom gf c (lowerCut H hw ha ja lo)
  have occ := inhabitedCodes H hw tw ha G lo
  have jt : j ∈ t := by
    rcases compareOrd H (leOrd ha cutoff.1) (leOrd ha ja) with l|l
    · exact (avoid (compose H (rowMono H tw lad ha hw occ l ja) inc)).elim
    · exact l
  obtain ⟨d,td⟩ := tailExists H j ha
  obtain ⟨z,_,vz⟩ := hw.1.1
  have da := tailAntitone H (fun i h => (vz i h).elim) td (baseTail H vz a ha)
  obtain ⟨A,hA,dm⟩ := lowerTail H G ja lo td
  exact cutInFiber H dom gf c hA
    (compose H (rowMono H tw lad ha hw occ (cutoff.2.2 j jt d td) da) dm)

theorem reverseFromTest (H : ZF V) {w a L C E Q P b t Z d : V}
    (hw : omega w) (tw : tower w a L C E Q) (ha : ord a)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (ta : le t a) (td : tail t a d)
    (every : Every Q a b Z) (inc : emb (row Q t) (el Z)) :
    emb (row Q b) (row Q d) := by
  obtain ⟨f,g,_,all⟩ := avoidingMap H hw tw ha ta G (inhabitedTop H ha lo) td inc
  obtain ⟨z,A,_,cl,l⟩ := every f g
  exact compose H l (all z A cl)

theorem rawAt (H : ZF V) {w a L C E Q P X B R p b : V}
    (hw : omega w) (tw : tower w a L C E Q) (ha : ord a)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (W : Presentation w X B R a Q P p) (ba : le b a) :
    ∃ q, Represents X R b Q q := by
  obtain ⟨d,g,k⟩ := project H hw tw ha ba G (inhabitedTop H ha lo)
  obtain ⟨q,gq,e⟩ := chain H W.quotient g
  refine ⟨q,gq,?_⟩
  intro x y hx hy
  obtain ⟨u,l⟩ := total W.quotient hx
  obtain ⟨v,r⟩ := total W.quotient hy
  obtain ⟨i,m⟩ := total g (typed W.quotient l).2
  obtain ⟨j,n⟩ := total g (typed W.quotient r).2
  exact (kerEq gq ((e x i).mpr ⟨u,l,m⟩) ((e y j).mpr ⟨v,r,n⟩)).trans
    ((kerEq g m n).symm.trans ((k u v (typed W.quotient l).2
      (typed W.quotient r).2).trans (W.agree b ba x y u v l r).symm))

theorem positiveAboveZero (H : ZF V) {w a L C E Q P b z : V}
    (hw : omega w) (tw : tower w a L C E Q) (lad : ladder w a L) (ha : ord a)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (ba : le b a) (zb : z ∈ b) (vz : void z) :
    ¬ emb (row Q b) (row Q z) := by
  obtain ⟨z',wz',v⟩ := hw.1.1
  have e : z' = z := ext H fun x => ⟨fun m => (v x m).elim,fun m => (vz x m).elim⟩
  subst z'
  obtain ⟨o,_,s⟩ := hw.1.2 z wz'
  have os : ord o := by
    have eq (x : V) (hx : x ∈ o) : x = z := ((s x).mp hx).elim (fun m => (vz x m).elim) id
    exact ⟨fun x hx y hy => (vz y ((eq x hx) ▸ hy)).elim,
      fun x hx y hy => (vz y ((eq x hx) ▸ hy)).elim⟩
  have ob : le o b := by
    rcases compareOrd H os (leOrd ha ba) with l|l
    · exact l
    rcases (s b).mp l with h|h
    · exact (vz b h).elim
    · exact (irref H z (h ▸ zb)).elim
  have oa : le o a := ob.elim (fun k => .inl (subOfLe ha ba _ k)) (fun k => k.symm ▸ ba)
  intro rev
  exact firstStrict H hw tw lad ha vz s oa (compose H
    (rowMono H tw lad ha hw (inhabitedCodes H hw tw ha G lo) ob ba) rev)

/-- Concrete positive-height prerequisites. The output basis is chosen
at a single height and has carrier exactly the specified code row. -/
def LocalLifts (charts : V → V → Prop) (w X B R a C : V) := ∀ b c, le b a → c ∈ b → ¬ void c →
  ∃ Y T, (∀ y, y ∈ Y ↔ row C c y) ∧ Basic w Y T ∧ charts c T ∧
    (∀ S, FullRelation X C c S → Selects w X B C c T S) ∧
    (∀ D, Core w X B D → RangeInto w X B R b D)

def ReverseCode (charts : V → V → Prop) (w X B R C E b c : V) := ∃ Y T g,
  (∀ y, y ∈ Y ↔ row C c y) ∧ Basic w Y T ∧ charts c T ∧ Reduction w X B R b C E c T g

theorem positiveObstruction (H : ZF V) {w a L C E Q X B R P p b c : V}
    (hw : omega w) (tw : tower w a L C E Q) (lad : ladder w a L) (ha : ord a)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (W : Presentation w X B R a Q P p) {charts : V → V → Prop} (localLifts : LocalLifts charts w X B R a C)
    (ba : le b a) (cb : c ∈ b) (rev : emb (row Q b) (row Q c)) :
    ¬ void c ∧ ReverseCode charts w X B R C E b c := by
  have pc : ¬ void c := fun v => positiveAboveZero H hw tw lad ha G lo ba cb v rev
  obtain ⟨Y,T,car,base,chart,sel,ran⟩ := localLifts b c ba cb pc
  obtain ⟨q,hq⟩ := rawAt H hw tw ha G lo W ba
  obtain ⟨g,hg⟩ := reverseToBorel H tw lad ha (.inl (subOfLe ha ba c cb)) pc hq sel ran rev
  exact ⟨pc,Y,T,g,car,base,chart,hg⟩

/-- A counterexample to the remaining implication supplies a specific
coded reduction, and the witnessing target rank is the actual tail. -/
theorem obstructionAtThreshold (H : ZF V) {w a L C E Q X B R P p b t Z : V}
    (hw : omega w) (tw : tower w a L C E Q) (lad : ladder w a L) (ha : ord a)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (W : Presentation w X B R a Q P p) {charts : V → V → Prop} (localLifts : LocalLifts charts w X B R a C)
    (ba : le b a) (cutoff : Threshold a b t)
    (every : Every Q a b Z) (inc : emb (row Q t) (el Z)) :
    ∃ c, tail t a c ∧ c ∈ b ∧ ¬ void c ∧ ReverseCode charts w X B R C E b c := by
  obtain ⟨c,tc,cb⟩ := cutoff.2.1
  exact ⟨c,tc,cb,positiveObstruction H hw tw lad ha G lo W localLifts ba cb
    (reverseFromTest H hw tw ha G lo cutoff.1 tc every inc)⟩
end IU4101
