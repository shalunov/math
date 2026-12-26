import IU4102CanonicalUnfolding
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def subsetGraphF (w U f : Nat) : F :=
  both (.all (.imp (.mem 0 (f+1)) (ex (ex
    (both (.mem 1 (w+3)) (both (subF 0 (U+3)) (pairF 2 1 0)))))))
    (.all (.imp (.mem 0 (w+1)) (totalF (f+1) 0)))

theorem subsetGraphS (s : Nat → V) (w U f : Nat) :
    sat (subsetGraphF w U f) s ↔ graph (s f) (el (s w)) (fun X => sub X (s U)) := by
  simp only [subsetGraphF,graph,el,sat,andS,exS,subS,pairS,totalS,push]

def descendantRunF (w L U z root D : Nat) : F :=
  both (subsetGraphF w U D) <|
    both (ex (both (valF (D+1) (z+1) 0) (twoF 0 (root+1) (root+1)))) <|
      .all <| .all <| .all <| .all <| .imp (succF 3 2) <|
        .imp (valF (D+4) 3 1) <| .imp (valF (D+4) 2 0) (descendantLayerF (L+4) (U+4) 1 0)

theorem descendantRunS (s : Nat → V) (w L U z root D : Nat) :
    sat (descendantRunF w L U z root D) s ↔ DescendantRun
      (s w) (s L) (s U) (s z) (s root) (s D) := by
  simp only [descendantRunF,DescendantRun,andS,subsetGraphS,exS,valS,twoS,sat,succS,descendantLayerS,push]

def CanonicalUnfoldedAt (w a L C U z A J x B : V) : Prop :=
  ∃ p D X I F', pair p a x ∧ pair B I F' ∧ DescendantRun w L U z p D ∧
    (∀ q, q ∈ X ↔ IsDescendant D q) ∧
    maps I X w ∧ (∀ q n, val I q n ↔ q ∈ X ∧ FirstWordName w L U z p J q n) ∧
    fam F' (el a) ∧ (∀ r f, val F' r f ↔ r ∈ a ∧ AlphabetBlock w C X I A r f)

def canonicalUnfoldedAtF (w a L C U z A J x B : Nat) : F :=
  ex <| ex <| ex <| ex <| ex <| both (pairF 4 (a+5) (x+5)) <|
    both (pairF (B+5) 1 0) <| both (descendantRunF (w+5) (L+5) (U+5) (z+5) 4 3) <|
    both (.all (iffF (.mem 0 3) (isDescendantF 4 0))) <| both (mapsF 1 2 (w+5)) <|
    both (.all (.all (iffF (valF 3 1 0) (both (.mem 1 4)
      (firstWordNameF (w+7) (L+7) (U+7) (z+7) 6 (J+7) 1 0))))) <|
    both (rankFamF (a+5) 0) <| .all <| .all <| iffF (valF 2 1 0)
      (both (.mem 1 (a+7)) (alphabetBlockF (w+7) (C+7) 4 3 (A+7) 1 0))

theorem canonicalUnfoldedAtS (s : Nat → V) (w a L C U z A J x B : Nat) :
    sat (canonicalUnfoldedAtF w a L C U z A J x B) s ↔ CanonicalUnfoldedAt
      (s w) (s a) (s L) (s C) (s U) (s z) (s A) (s J) (s x) (s B) := by
  simp only [canonicalUnfoldedAtF,CanonicalUnfoldedAt,exS,andS,pairS,descendantRunS,sat,iffS,
    isDescendantS,mapsS,valS,firstWordNameS,rankFamS,alphabetBlockS,push]

/-- All rank rosters and the exact occurrence names can be produced
uniformly for one code, with unique literal output bytes in the
given model when the global word numbering is held fixed. -/
theorem actualCanonicalUnfoldedAt (H : ZF V) {w a L C E Q U z A J x : V}
    (hw : omega w) (lad : ladder w a L) (tw : tower w a L C E Q)
    (slots : ∀ i, le i a → lim i → ∀ n, LadderDomain L i n ↔ n ∈ w)
    (zw : z ∈ w) (zz : void z) (dom : ∀ p, p ∈ U ↔ RankedCode C a p)
    (gA : fam A (fun r => le r a)) (tA : ∀ r x, val A r x → row C r x)
    (gJ : graph J (history w) (el w)) (iJ : inj J) (cx : row C a x) :
    ∃ B, ∀ B', CanonicalUnfoldedAt w a L C U z A J x B' ↔ B' = B := by
  obtain ⟨p,px⟩ := pairExists H a x
  have pu := (dom p).mpr ⟨a,x,.inr rfl,cx,px⟩
  obtain ⟨D,hD⟩ := actualDescendantRun (L := L) H hw zw zz pu
  obtain ⟨X,hX⟩ := descendantSet H hD
  obtain ⟨I,gI,iI,eI⟩ := actualFirstWordNames H hw lad tw slots zz pu dom hD hX gJ iJ
  have tX (q r x : V) (qX : q ∈ X) (p' : pair q r x) : row C r x := by
    obtain ⟨n,S,ns,qs⟩ := (hX q).mp qX
    obtain ⟨r',x',_,cx',pp⟩ := (dom q).mp ((typed hD.1 ns).2 q qs)
    obtain ⟨e,e'⟩ := pairInj pp p'
    subst r'; subst x'
    exact cx'
  obtain ⟨F',gF,eF⟩ := actualAlphabetBank H hw gA tA tX iI
  obtain ⟨B,eb⟩ := pairExists H I F'
  refine ⟨B,fun B' => ⟨?_,fun e => ⟨p,D,X,I,F',px,e.symm ▸ eb,hD,hX,gI,eI,gF,eF⟩⟩⟩
  rintro ⟨p',D',X',I',G,px',eb',gD',eX',gI',eI',gG,eG⟩
  have e := pairEq H px' px
  subst p'
  have e := descendantRunUnique H hw zz gD' hD
  subst D'
  have e := ext H fun q => (eX' q).trans (hX q).symm
  subst X'
  have e := graphValUnique H gI' gI fun q n => (eI' q n).trans (eI q n).symm
  subst I'
  have e := graphValUnique H gG gF fun r f => (eG r f).trans (eF r f).symm
  subst G
  exact pairEq H eb' eb

/-- Internal Replacement simultaneously unfolds every actual
top code of the original tower. This supplies one stable piece
of the causal lower-direction construction, not a choice of
one representative per quotient class. -/
theorem actualCanonicalUnfoldedBank (H : ZF V) {w a L C E Q U z A J : V}
    (hw : omega w) (lad : ladder w a L) (tw : tower w a L C E Q)
    (slots : ∀ i, le i a → lim i → ∀ n, LadderDomain L i n ↔ n ∈ w)
    (zw : z ∈ w) (zz : void z) (dom : ∀ p, p ∈ U ↔ RankedCode C a p)
    (gA : fam A (fun r => le r a)) (tA : ∀ r x, val A r x → row C r x)
    (gJ : graph J (history w) (el w)) (iJ : inj J) :
    ∃ T, fam T (row C a) ∧
      ∀ x B, val T x B ↔ row C a x ∧ CanonicalUnfoldedAt w a L C U z A J x B := by
  exact makeGraph H (rowSet tw.1 (.inr rfl)) (CanonicalUnfoldedAt w a L C U z A J)
    (ex (both (pairF 1 2 0) (canonicalUnfoldedAtF 3 4 5 6 7 8 9 10 2 0)))
    (push w (push a (push L (push C (push U (push z (push A fun _ => J)))))))
    (by intros; simp only [exS,andS,pairS,canonicalUnfoldedAtS,push])
    (fun _ _ _ _ => trivial)
    (fun _ cx => actualCanonicalUnfoldedAt H hw lad tw slots zw zz dom gA tA gJ iJ cx)

end IU4102.Native
