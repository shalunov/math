import IU4102OccurrencePath
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Every child of a genuine occurrence can be read literally, regardless
of repetitions or the default chosen in an unrelated position. -/
theorem unfoldedChildSlot (H : ZF V) {w a L C E Q z f A U D X I T p i x j y n : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (rec : UnfoldedRecords w a L C E z f A U D X I T p)
    (ia : le i a) (occ : ∃ q, q ∈ X ∧ pair q i x)
    (child : CodeChild L i x n j y) :
    ∃ g k, val T j g ∧ k ∈ w ∧ val g k y := by
  obtain ⟨q,qx,qi⟩ := occ
  have source := (rec.descendants q).mp qx
  obtain ⟨m,S,ms,qs⟩ := source
  obtain ⟨r,t,_,ct,qt⟩ := (rec.domain q).mp ((typed rec.layer.1 ms).2 q qs)
  obtain ⟨e,e'⟩ := pairInj qt qi
  subst r; subst t
  obtain ⟨ji,cy⟩ := codeChildTyped H lad tw ia ct child
  have ja := subOfLe ha ia j ji
  obtain ⟨b,by'⟩ := pairExists H j y
  have bx := (rec.descendants b).mpr (descendantChild hw rec.layer ⟨m,S,ms,qs⟩
    ((rec.domain b).mpr ⟨j,y,.inl ja,cy,by'⟩) ⟨i,x,j,y,n,qi,by',child⟩)
  obtain ⟨g,jg⟩ := total rec.alphabet.1 ja
  obtain ⟨_,_,rg,eg⟩ := ((rec.alphabet.2 j g).mp jg).2
  obtain ⟨k,ky⟩ := (seenAlphabetSlots hw rec.injection.1 eg).mpr (.inr ⟨b,bx,by'⟩)
  exact ⟨g,k,jg,(typed rg ky).1,ky⟩

theorem unfoldedSuccessorCover (H : ZF V) {w a L C E Q z f A U D X I T p i x j g : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (rec : UnfoldedRecords w a L C E z f A U D X I T p)
    (ia : le i a) (occ : ∃ q, q ∈ X ∧ pair q i x)
    (sj : succ j i) (jg : val T j g) : RosterCovers E j x g := by
  intro n y ny
  obtain ⟨g',k,jg',_,ky⟩ := unfoldedChildSlot H hw ha lad tw rec ia occ
    (show CodeChild L i x n j y from .inl ⟨sj,ny⟩)
  have e := unique rec.alphabet.1 jg' jg
  subst g'
  obtain ⟨ja,_,_,rg,_⟩ := (rec.alphabet.2 j g).mp jg
  exact ⟨k,y,ky,(towerEquiv H tw lad ha (.inl ja)).1 y (typed rg ky).2⟩

theorem unfoldedRungLiteral (H : ZF V) {w a L C E Q z f A U D X I T p i x path : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (rec : UnfoldedRecords w a L C E z f A U D X I T p)
    (ia : le i a) (li : lim i) (cx : row C i x) (occ : ∃ q, q ∈ X ∧ pair q i x)
    (dp : DigitPath w L T z i x path) :
    ∀ n y, val x n y → ∀ k, val path n k → ∀ j g, rel L i n j → val T j g → val g k y := by
  intro n y ny k nk j g nj jg
  obtain ⟨h,m,jh,mw,my⟩ := unfoldedChildSlot H hw ha lad tw rec ia occ
    (show CodeChild L i x n j y from .inr ⟨li,nj,ny⟩)
  rcases ((dp.2 n k).mp nk).2 with ⟨_,⟨r,h',u,nr,rh,nu,ku⟩,_⟩|⟨_,no⟩
  · have e := ladderRankUnique lad nr nj
    subst r
    have e := unique rec.alphabet.1 rh jg
    have e' := unique ((limitDiagramRow tw ia li x).mp cx).1 nu ny
    subst h'; subst u
    exact ku
  · exact (no ⟨m,mw,j,h,y,nj,jh,ny,my⟩).elim

/-- Keep the actual graph from canonical unfolding and recover all the
root marks for this same graph. No second naming or alphabet is chosen. -/
theorem canonicalRecords (H : ZF V) {w a L C E Q U z A J f b : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (slots : ∀ i, le i a → lim i → ∀ n, LadderDomain L i n ↔ n ∈ w)
    (zz : void z) (dom : ∀ p, p ∈ U ↔ RankedCode C a p)
    (gJ : graph J (history w) (el w)) (iJ : inj J) (cf : row C a f)
    (can : CanonicalUnfoldedAt w a L C U z A J f b) :
    ∃ D X I T p, pair b I T ∧ UnfoldedRecords w a L C E z f A U D X I T p := by
  obtain ⟨p,D,X,I,T,pf,bt,run,desc,gI,eI,gT,eT⟩ := can
  obtain ⟨I',gI',iI',eI'⟩ := actualFirstWordNames H hw lad tw slots zz
    ((dom p).mpr ⟨a,f,.inr rfl,cf,pf⟩) dom run desc gJ iJ
  have e := graphValUnique H gI' gI fun q k => (eI' q k).trans (eI q k).symm
  subst I'
  refine ⟨D,X,I,T,p,bt,dom,pf,run,desc,⟨gI,iI'⟩,⟨gT,eT⟩,?_⟩
  intro r n Z ra
  obtain ⟨g,rg⟩ := total gT ra
  obtain ⟨_,_,_,eg⟩ := ((eT r g).mp rg).2
  refine (exactAlphabetMarks H hw ha lad tw dom cf pf run desc gI eg).trans ?_
  constructor
  · rintro ⟨k,x,m,u⟩
    exact ⟨g,k,x,rg,m,u⟩
  · rintro ⟨h,k,x,rh,m,u⟩
    exact ⟨k,x,(unique gT rh rg) ▸ m,u⟩

end IU4102.Native
