import IU4102LimitPrefixMap
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def evaluatedMatchF (B E i D U : Nat) : F :=
  ex <| ex <| ex <| ex <| both (valF (B+4) (D+4) 3) <| both (valF (B+4) (U+4) 2) <|
    both (valF 3 (i+4) 1) <| both (valF 2 (i+4) 0) <|
      both (hitF (E+4) (i+4) 1 0) (hitF (E+4) (i+4) 0 1)

theorem evaluatedMatchS (s : Nat → V) (B E i D U : Nat) :
    sat (evaluatedMatchF B E i D U) s ↔ EvaluatedMatch (s B) (s E) (s i) (s D) (s U) := by
  simp only [evaluatedMatchF,EvaluatedMatch,exS,andS,valS,hitS,push]

def PrefixUpperCode (X C E B u G : V) : Prop :=
  graph G (el X) (row C u) ∧ ∀ D U x y, val G D x → val G U y →
    (rel E u x y ↔ ∀ i, i ∈ u → EvaluatedMatch B E i D U)

def prefixUpperCodeF (X C E B u G : Nat) : F :=
  both (rankedRosterF X C u G) <| .all <| .all <| .all <| .all <|
    .imp (valF (G+4) 3 1) <| .imp (valF (G+4) 2 0) <|
    iffF (relF (E+4) (u+4) 1 0)
      (.all (.imp (.mem 0 (u+5)) (evaluatedMatchF (B+5) (E+5) 0 4 3)))

theorem prefixUpperCodeS (s : Nat → V) (X C E B u G : Nat) :
    sat (prefixUpperCodeF X C E B u G) s ↔ PrefixUpperCode (s X) (s C) (s E) (s B) (s u) (s G) := by
  simp only [prefixUpperCodeF,PrefixUpperCode,rankedRosterS,RankedRoster,andS,sat,valS,iffS,
    relS,evaluatedMatchS,push]

/-- Internal ordinal induction, on the one original complete raw space,
constructs a comparison into the canonical code row at every prefix.
A limit packs actual prior rosters directly, while a successor combines
its previously proved prefix code and the new full roster. -/
theorem actualAllPrefixUpperMaps (H : ZF V) {w a L C E Q X B : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (dom : ∀ u, le u a → lim u → ∀ k, LadderDomain L u k ↔ k ∈ w)
    (cnt : emb (el a) (el w)) (hB : fam B (el X))
    (typedB : ∀ D J, val B D J → fam J (el a) ∧ ∀ i f, val J i f → RankedRoster w C i f) :
    ∀ u, le u a → ∃ G, PrefixUpperCode X C E B u G := by
  obtain ⟨A,hA,tA⟩ := occupiedBank H hw ha lad tw
  obtain ⟨G,K,hG,hK,tags⟩ := actualBinaryTagBanks H hw ha tw lad
  obtain ⟨D,d⟩ := adjunction H a a
  obtain ⟨N,en⟩ := sep H D (fun u => ¬ ∃ F', PrefixUpperCode X C E B u F')
    (.imp (ex (prefixUpperCodeF 2 3 4 5 1 0)) .bot)
    (push X (push C (push E fun _ => B)))
    (by intro; simp only [sat,exS,prefixUpperCodeS,push,Not])
  intro u ua
  apply Classical.byContradiction
  intro no
  have uN := (en u).mpr ⟨(d u).mpr ua,no⟩
  obtain ⟨i,iN,least⟩ := H.2.1 N (fun z => z u uN)
  obtain ⟨iD,ni⟩ := (en i).mp iN
  have ia := (d i).mp iD
  apply ni
  by_cases zi : void i
  · obtain ⟨x,ix⟩ := total hA ia
    have cx := tA i x ix
    obtain ⟨F',gf,ef⟩ := constantGraph (A := el X) (B := row C i) H ⟨X,fun _ => Iff.rfl⟩ (c := x) cx
    refine ⟨F',gf,?_⟩
    intro D U y z dy uz
    have eq := towerEquiv H tw lad ha ia
    have yx := ((ef D y).mp dy).2
    have zx := ((ef U z).mp uz).2
    subst y; subst z
    exact ⟨fun _ r ri => (zi r ri).elim,fun _ => eq.1 x cx⟩
  by_cases si : ∃ b, succ b i
  · obtain ⟨b,sb⟩ := si
    have bi := (sb b).mpr (.inr rfl)
    have ba : le b a := .inl (subOfLe ha ia b bi)
    obtain ⟨F',gf,ef⟩ : ∃ F', PrefixUpperCode X C E B b F' := by
      apply Classical.byContradiction
      intro h
      exact least b bi ((en b).mpr ⟨(d b).mpr ba,h⟩)
    obtain ⟨g,bg⟩ := total hG ba
    obtain ⟨h,bh⟩ := total hK ba
    obtain ⟨x,bx⟩ := total hA ba
    obtain ⟨F'',hF,_,fF⟩ := actualSuccessorPrefixStep H hw ha lad tw ia sb hB typedB gf ef
      (tags b g h bg bh) (tA b x bx)
    exact ⟨F'',hF,fF⟩
  · have li : lim i := ⟨zi,si⟩
    exact actualLimitPrefixMap H hw ha lad tw ia li (dom i ia li) cnt hB typedB

theorem allTripleOmegaSlots (H : ZF V) {w a L z : V} (hw : omega w) (ha : ord a) (lad : ladder w a L)
    (zz : void z) (triples : ∀ t n y, rel L t n y → TripleRank w a z y) :
    ∀ u, le u a → lim u → ∀ n, LadderDomain L u n ↔ n ∈ w := by
  intro u ua lu n
  obtain ⟨f,uf⟩ := total lad.1 (x := u) ⟨ua,lu⟩
  rcases lad.2 u f uf with wrong|ok
  · have zu := emptyBelow H zz (leOrd ha ua) lu.1
    exact (tripleRankPositive H hw zz (triples u z z ⟨f,uf,wrong.2 z zu⟩) zz).elim
  · constructor
    · rintro ⟨y,g,ug,gy⟩
      exact (typed ok.1 ((unique lad.1 ug uf) ▸ gy)).1
    · intro nw
      obtain ⟨y,ny⟩ := total ok.1 nw
      exact ⟨y,f,uf,ny⟩

end IU4102.Native
