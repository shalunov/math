import IU4102InitialTower
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- The top-limit rank packer is also a map at the code level for an
arbitrary actual input bank of typed rosters, regardless of where the
rosters were evaluated. In particular they may be a prefix of a larger
raw address system. -/
theorem limitPrefixMap (H : ZF V) {w a L C E Q X B : V}
    (hw : omega w) (ha : ord a) (la : lim a) (lad : ladder w a L)
    (tw : tower w a L C E Q) (dom : ∀ k, LadderDomain L a k ↔ k ∈ w)
    (cnt : emb (el a) (el w)) (hB : fam B (el X))
    (typedB : ∀ D J, val B D J → fam J (el a) ∧ ∀ i f, val J i f → RankedRoster w C i f) :
    ∃ F', graph F' (el X) (row C a) ∧
      ∀ D U x y, val F' D x → val F' U y →
        (rel E a x y ↔ ∀ i, i ∈ a → EvaluatedMatch B E i D U) := by
  obtain ⟨I,hI,ii⟩ := cnt
  obtain ⟨K,hK,ik,high⟩ := actualLimitRankPacking H hw ha la lad dom hI ii
  obtain ⟨A,hA,typeA⟩ := occupiedBank H hw ha lad tw
  obtain ⟨M,hM,eM⟩ := uniformCodeLiftBank (C := C) H hw ha lad hA
  have one (D J : V) (DJ : val B D J) :=
    packedLimitCodeExists H hw ha la lad tw dom hI ii ik high hA typeA hM eM
      (typedB D J DJ).1 (typedB D J DJ).2
  obtain ⟨F',hf,ef⟩ := makeGraph (A := el X) (B := row C a) H
    ⟨X,fun _ => Iff.rfl⟩ (RawPackedCode w L a I K A M B)
    (ex (both (pairF 1 2 0) (rawPackedCodeF 3 4 5 6 7 8 9 10 2 0)))
    (push w (push L (push a (push I (push K (push A (push M fun _ => B)))))))
    (by intros; simp only [exS,andS,pairS,rawPackedCodeS,push])
    (by
      rintro D r _ ⟨J,dj,h⟩
      obtain ⟨g,cg,eg⟩ := one D J dj
      exact ((eg r).mp h).symm ▸ cg)
    (by
      intro D DX
      obtain ⟨J,dj⟩ := total hB DX
      obtain ⟨f,_,ef⟩ := one D J dj
      refine ⟨f,fun g => ⟨?_,fun e => ⟨J,dj,(ef g).mpr e⟩⟩⟩
      rintro ⟨J',dj',gd⟩
      exact (ef g).mp ((unique hB dj' dj) ▸ gd))
  refine ⟨F',hf,?_⟩
  intro D U x y dx uy
  obtain ⟨_,J,dJ,hJ⟩ := (ef D x).mp dx
  obtain ⟨_,S,uS,hS⟩ := (ef U y).mp uy
  obtain ⟨jJ,tj⟩ := typedB D J dJ
  obtain ⟨sS,ts⟩ := typedB U S uS
  have kernel := packedLimitReflect H hw ha la lad tw dom hI hK ii ik high hA typeA eM jJ tj sS ts
    (typed hf dx).2 (typed hf uy).2 hJ hS
  refine kernel.trans ⟨?_,?_⟩
  · intro h i ia
    obtain ⟨f,if'⟩ := total jJ ia
    obtain ⟨g,ig⟩ := total sS ia
    exact ⟨J,S,f,g,dJ,uS,if',ig,h i f g ia if' ig⟩
  · intro h i f g ia if' ig
    obtain ⟨J',S',f',g',dJ',uS',if'',ig',hh⟩ := h i ia
    have e := unique hB dJ' dJ
    have e' := unique hB uS' uS
    subst J'; subst S'
    have e := unique jJ if'' if'
    have e' := unique sS ig' ig
    subst f'; subst g'
    exact hh

def HistoryTruncate (B u D r : V) : Prop := ∃ J, val B D J ∧ past J u r

def historyTruncateF (B u D r : Nat) : F :=
  ex (both (valF (B+1) (D+1) 0) (pastF 0 (u+1) (r+1)))

theorem historyTruncateS (s : Nat → V) (B u D r : Nat) :
    sat (historyTruncateF B u D r) s ↔ HistoryTruncate (s B) (s u) (s D) (s r) := by
  simp only [historyTruncateF,HistoryTruncate,exS,andS,valS,pastS,push]

theorem prefixHistoryBank (H : ZF V) {X B u : V} (hB : fam B (el X)) :
    ∃ B', fam B' (el X) ∧
      ∀ D r, val B' D r ↔ D ∈ X ∧ HistoryTruncate B u D r := by
  exact makeGraph H ⟨X,fun _ => Iff.rfl⟩ (HistoryTruncate B u)
    (ex (both (pairF 1 2 0) (historyTruncateF 3 4 2 0))) (push B fun _ => u)
    (by intros; simp only [exS,andS,pairS,historyTruncateS,push])
    (fun _ _ _ _ => trivial) (by
      intro D DX
      obtain ⟨J,dJ⟩ := total hB DX
      obtain ⟨r,pr⟩ := pastExists H J u
      refine ⟨r,fun s => ⟨?_,fun e => ⟨J,dJ,e.symm ▸ pr⟩⟩⟩
      rintro ⟨K,dK,ps⟩
      exact pastUnique H ((unique hB dK dJ) ▸ ps) pr)

theorem hitCongr {E E' i f g : V} (r : ∀ x y, rel E i x y ↔ rel E' i x y) :
    hit E i f g ↔ hit E' i f g := by simp only [hit,r]

theorem matchesTruncate {X B B' E E' u i D U : V}
    (hB : fam B (el X)) (hB' : fam B' (el X))
    (er : ∀ D r, val B' D r ↔ D ∈ X ∧ HistoryTruncate B u D r)
    (relEq : ∀ x y, rel E' i x y ↔ rel E i x y) (iu : i ∈ u) :
    EvaluatedMatch B' E' i D U ↔ EvaluatedMatch B E i D U := by
  constructor
  · rintro ⟨r,s,f,g,dr,us,if',ig,l,r'⟩
    obtain ⟨_,J,dJ,pr⟩ := (er D r).mp dr
    obtain ⟨_,K,uK,ps⟩ := (er U s).mp us
    exact ⟨J,K,f,g,dJ,uK,((valPast pr).mp if').2,((valPast ps).mp ig).2,
      (hitCongr relEq).mp l,(hitCongr relEq).mp r'⟩
  · rintro ⟨J,K,f,g,dJ,uK,if',ig,l,r'⟩
    obtain ⟨r,dr⟩ := total hB' (typed hB dJ).1
    obtain ⟨s,us⟩ := total hB' (typed hB uK).1
    obtain ⟨_,J',dJ',pr⟩ := (er D r).mp dr
    obtain ⟨_,K',uK',ps⟩ := (er U s).mp us
    have e := unique hB dJ' dJ
    have e' := unique hB uK' uK
    subst J'; subst K'
    exact ⟨r,s,f,g,dr,us,(valPast pr).mpr ⟨iu,if'⟩,(valPast ps).mpr ⟨iu,ig⟩,
      (hitCongr relEq).mpr l,(hitCongr relEq).mpr r'⟩

/-- The limit prefix upper map is on the original raw space, even if
some of its addressed rosters are for later trees. The existing roster
codes are retained verbatim; only the target tower is restricted. -/
theorem actualLimitPrefixMap (H : ZF V) {w a L C E Q X B u : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ua : le u a) (lu : lim u) (dom : ∀ k, LadderDomain L u k ↔ k ∈ w)
    (cnt : emb (el a) (el w)) (hB : fam B (el X))
    (typedB : ∀ D J, val B D J → fam J (el a) ∧ ∀ i f, val J i f → RankedRoster w C i f) :
    ∃ F', graph F' (el X) (row C u) ∧
      ∀ D U x y, val F' D x → val F' U y →
        (rel E u x y ↔ ∀ i, i ∈ u → EvaluatedMatch B E i D U) := by
  obtain ⟨L',C',E',Q',l',t',lEq,cEq,eEq,_⟩ := actualInitialTower H ha ua tw lad
  obtain ⟨I,hI,ii⟩ := cnt
  obtain ⟨I',rI⟩ := pastExists H I u
  have hI' := pastMaps hI (subOfLe ha ua) rI
  have cnt' : emb (el u) (el w) := ⟨I',hI',fun x y n xn yn =>
    ii x y n ((valPast rI).mp xn).2 ((valPast rI).mp yn).2⟩
  have dom' (k : V) : LadderDomain L' u k ↔ k ∈ w :=
    (exists_congr fun r => lEq u k r (.inr rfl)).trans (dom k)
  obtain ⟨B',hb',eb'⟩ := prefixHistoryBank (u := u) H hB
  have types (D r : V) (dr : val B' D r) : fam r (el u) ∧
      ∀ i f, val r i f → RankedRoster w C' i f := by
    obtain ⟨_,J,dJ,pr⟩ := (eb' D r).mp dr
    have jj := typedB D J dJ
    have e : (fun i => i ∈ u ∧ i ∈ a) = el u := funext fun i => propext
      ⟨And.left,fun h => ⟨h,subOfLe ha ua i h⟩⟩
    refine ⟨e ▸ familyPast jj.1 pr,?_⟩
    intro i f r'
    have ⟨iu,jf⟩ := (valPast pr).mp r'
    exact retype (jj.2 i f jf) (fun k x kx => (cEq i x (.inl iu)).mpr (typed (jj.2 i f jf) kx).2)
  obtain ⟨F',gf,ef⟩ := limitPrefixMap H hw (leOrd ha ua) lu l' t' dom' cnt' hb' types
  refine ⟨F',retype gf (fun _ y h => (cEq u y (.inr rfl)).mp (typed gf h).2),?_⟩
  intro D U x y dx uy
  exact ((eEq u x y (.inr rfl)).symm.trans (ef D U x y dx uy)).trans
    (forall_congr' fun i => imp_congr_right fun iu =>
      matchesTruncate hB hb' eb' (fun x y => eEq i x y (.inl iu)) iu)

end IU4102.Native
