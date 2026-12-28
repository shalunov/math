import S4104Ezero
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace IU4104.Successive
open IU4102 IU4103 IU4103.Form IU4101 IU4102.Native
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ K P j m z o : V}

/- transfinite.tex tf:adsuccessive lines 2284–2306.
There is no family of bounds or of injections to choose. -/
def LocalBounds (w Q a θ K : V) := ∀ i, i ∈ θ → ∀ A,
  cls (row Q a) (meet K i) A → ∃ Z, emb (Restricted K i A) (el Z) ∧
    ¬emb (Orbit w) (el Z)

def Both (w Q a θ K o : V) :=
  (NoNext Q a θ K o → Joint Q a θ K) ∧ (LocalBounds w Q a θ K → Joint Q a θ K)

/-- Both the quotient and the local bound have literal set quantifiers.
Z is inside the scope of A, and q is the actual class map. -/
theorem boundsOnObjects (H : ZF V) (r : Observations Q a θ K) {F : V}
    (h : Prefixes Q a θ K F) :
    LocalBounds w Q a θ K ↔ ∀ i, i ∈ θ → ∀ A, cls (row Q a) (rel F i) A →
      ∃ U q, QuotientData K i A U q ∧
        ∃ Z, emb (el U) (el Z) ∧ ¬emb (Orbit w) (el Z) := by
  constructor
  · intro l i hi A c
    have d := (prefixClassIff h (.inl hi)).mp c
    obtain ⟨U,q,f⟩ := restrictedExists H r hi d
    obtain ⟨Z,g,n⟩ := l i hi A d
    have u : Restricted K i A = el U := funext fun B => propext (f.1 B).symm
    exact ⟨U,q,f,Z,u ▸ g,n⟩
  intro v i hi A c
  obtain ⟨U,q,d,Z,g,n⟩ := v i hi A ((prefixClassIff h (.inl hi)).mpr c)
  have u : el U = Restricted K i A := funext fun B => propext (d.1 B)
  exact ⟨Z,u ▸ g,n⟩

/-- This implication needs no canonization or interval hypotheses. -/
theorem sufficientCondition (H : ZF V) (hw : omega w) (ad : AD w)
    (ha : ord a) (pos : ¬void a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (hz : void z) (s : succ z o) (b : LocalBounds w Q a θ K) :
    NoNext Q a θ K o := by
  have oa := upTo H ha (emptyBelow H hz ha pos) s
  have e := finiteChangesIntoOne H hw ad ha lad tw oa hz s
  intro i hi A c f
  obtain ⟨Z,g,n⟩ := b i hi A c
  exact n (compose H (compose H e f) g)

/-- Both printed clauses after a *single* cut pullback of the given
ordinal sequence, with the interval witnesses on that same P. -/
theorem bothAfterPullback (H : ZF V) (hw : omega w) (ad : AD w)
    (ha : ord a) (pos : ¬void a) (ot : ord θ)
    (lad : ladder w a L) (tw : tower w a L C E Q) (hz : void z) (s : succ z o)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (r : Observations Q a θ K) (h : CutPullback Q a P θ K j m) :
    Both w Q a θ K o := by
  have main := afterPullback H hw ha ot lad tw hz s G lo r h
  exact ⟨main,fun b => main (sufficientCondition H hw ad ha pos lad tw hz s b)⟩

theorem bothAfterCanonization (H : ZF V) {X B W p : V}
    (hw : omega w) (ad : AD w) (ha : ord a) (pos : ¬void a) (ot : ord θ)
    (lad : ladder w a L) (tw : tower w a L C E Q) (hz : void z) (s : succ z o)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (pr : Presentation w X B W a Q P p) (sim : Simultaneous w X B W a)
    (r : Observations Q a θ K) : Both w Q a θ K o := by
  obtain ⟨j,m,h⟩ := commonDescent H G pr sim ot (r.legalEmpty hz)
    (rowSet tw.2.2.1 (.inr rfl))
  exact bothAfterPullback H hw ad ha pos ot lad tw hz s G lo r h

/-- The coded version also returns the prefix relation family, all its
restricted quotient objects, and the implication for their class maps. -/
theorem codedAfterPullback (H : ZF V) (hw : omega w) (ad : AD w)
    (ha : ord a) (pos : ¬void a) (ot : ord θ)
    (lad : ladder w a L) (tw : tower w a L C E Q) (hz : void z) (s : succ z o)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (r : Observations Q a θ K) (h : CutPullback Q a P θ K j m) :
    ∃ F, Prefixes Q a θ K F ∧
      (∀ i, i ∈ θ → ∀ A, cls (row Q a) (rel F i) A → ∃ U q, QuotientData K i A U q) ∧
      ((∀ i, i ∈ θ → ∀ A, cls (row Q a) (rel F i) A →
          ∀ U q, QuotientData K i A U q → ¬emb (row Q o) (el U)) ∨
       (∀ i, i ∈ θ → ∀ A, cls (row Q a) (rel F i) A →
          ∃ U q, QuotientData K i A U q ∧ ∃ Z, emb (el U) (el Z) ∧ ¬emb (Orbit w) (el Z)) →
       ∃ A, cls (row Q a) (rel F θ) A ∧
          ∃ f, graph f (row Q a) (el A) ∧ inj f ∧ onto f (el A)) := by
  obtain ⟨F,g⟩ := prefixesExist H (rowSet tw.2.2.1 (show le a a from .inr rfl)) θ K
  have d := bothAfterPullback H hw ad ha pos ot lad tw hz s G lo r h
  refine ⟨F,g,fun i hi A c => restrictedExists H r hi
    ((prefixClassIff g (.inl hi)).mp c),fun t => ?_⟩
  have jnt : Joint Q a θ K := t.elim (fun n => d.1 ((nextOnObjects H r g).mpr n))
    (fun b => d.2 ((boundsOnObjects H r g).mpr b))
  obtain ⟨A,c,b⟩ := jnt
  exact ⟨A,(prefixClassIff g (.inr rfl)).mpr c,b⟩
end IU4104.Successive
