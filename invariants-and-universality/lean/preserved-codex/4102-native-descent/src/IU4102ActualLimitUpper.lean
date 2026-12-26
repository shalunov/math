import IU4102PackedLimitReflect
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def RawPackedCode (w L a I K O N B D f : V) : Prop :=
  ∃ J, val B D J ∧ PackedLimitCode w L a I K O N J f

def rawPackedCodeF (w L a I K O N B D f : Nat) : F :=
  ex (both (valF (B+1) (D+1) 0)
    (packedLimitCodeF (w+1) (L+1) (a+1) (I+1) (K+1) (O+1) (N+1) 0 (f+1)))

theorem rawPackedCodeS (s : Nat → V) (w L a I K O N B D f : Nat) :
    sat (rawPackedCodeF w L a I K O N B D f) s ↔ RawPackedCode
      (s w) (s L) (s a) (s I) (s K) (s O) (s N) (s B) (s D) (s f) := by
  simp only [rawPackedCodeF,RawPackedCode,exS,andS,valS,packedLimitCodeS,push]

/-- Upper half of the actual comparison X/P_a → Q_a for a nonzero
limit height. Each raw roster is one genuine code one rank up. A single
internal slot schedule assigns all these codes to distinct high enough
positions in the same top ladder and fills unused positions literally. -/
theorem actualLimitQuotientEmbedding (H : ZF V) {w a L C E Q W A G K M P X B F' Y p : V}
    (hw : omega w) (ha : ord a) (la : lim a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (dom : ∀ k, LadderDomain L a k ↔ k ∈ w) (cnt : emb (el a) (el w))
    (hB : fam B (el X))
    (eB : ∀ D J, val B D J ↔ D ∈ X ∧ RawEvaluation w C a L W A G K M P D J)
    (hF : RankLabels X a F')
    (eF : ∀ i f, val F' i f ↔ i ∈ a ∧ ComputedLabelRow X B C E i f)
    (qp : LabelQuotient X Y a F' p) : emb (el Y) (row Q a) := by
  obtain ⟨I,hI,ii⟩ := cnt
  obtain ⟨T,hT,it,ht⟩ := actualLimitRankPacking H hw ha la lad dom hI ii
  obtain ⟨O,hO,tO⟩ := occupiedBank H hw ha lad tw
  obtain ⟨N,hN,eN⟩ := uniformCodeLiftBank (C := C) H hw ha lad hO
  have ty (D J : V) (dj : val B D J) (i f : V) (v : val J i f) : RankedRoster w C i f := by
    have e := ((eB D J).mp dj).2
    exact (e.2 i f (typed e.1 v).1 v).choose_spec.2.1
  have code (D J : V) (dj : val B D J) :=
    packedLimitCodeExists H hw ha la lad tw dom hI ii it ht hO tO hN eN ((eB D J).mp dj).2.1 (ty D J dj)
  obtain ⟨F,hF',eF'⟩ := makeGraph (A := el X) (B := row C a) H
    ⟨X,fun _ => Iff.rfl⟩ (RawPackedCode w L a I T O N B)
    (ex (both (pairF 1 2 0) (rawPackedCodeF 3 4 5 6 7 8 9 10 2 0)))
    (push w (push L (push a (push I (push T (push O (push N fun _ => B)))))))
    (by intros; simp only [exS,andS,pairS,rawPackedCodeS,push])
    (by
      rintro D f _ ⟨J,dj,h⟩
      obtain ⟨g,cg,eg⟩ := code D J dj
      exact ((eg f).mp h).symm ▸ cg)
    (by
      intro D DX
      obtain ⟨J,dj⟩ := total hB DX
      obtain ⟨f,_,ef⟩ := code D J dj
      refine ⟨f,fun g => ⟨?_,fun e => ⟨J,dj,(ef g).mpr e⟩⟩⟩
      rintro ⟨S,ds,gf⟩
      exact (ef g).mp ((unique hB ds dj) ▸ gf))
  have compare (D U f g : V) (df : val F D f) (ug : val F U g) :
      rel E a f g ↔ TopAgreement F' a D U := by
    obtain ⟨_,J,dJ,hJ⟩ := (eF' D f).mp df
    obtain ⟨_,S,uS,hS⟩ := (eF' U g).mp ug
    have dj := ((eB D J).mp dJ).2.1
    have us := ((eB U S).mp uS).2.1
    have pf := packedLimitReflect H hw ha la lad tw dom hI hT ii it ht hO tO eN dj (ty D J dJ)
      us (ty U S uS) (typed hF' df).2 (typed hF' ug).2 hJ hS
    refine pf.trans ⟨?_,?_⟩
    · intro h i ia
      obtain ⟨x,ix⟩ := total dj ia
      obtain ⟨y,iy⟩ := total us ia
      exact (computedAgreement H ha lad tw eB hF eF ia).mpr
        ⟨J,S,x,y,dJ,uS,ix,iy,h i x y ia ix iy⟩
    · intro h i x y ia ix iy
      obtain ⟨J',S',x',y',dJ',uS',ix',iy',m⟩ := (computedAgreement H ha lad tw eB hF eF ia).mp (h i ia)
      have e := unique hB dJ' dJ
      have e' := unique hB uS' uS
      subst J'; subst S'
      have e := unique dj ix' ix
      have e' := unique us iy' iy
      subst x'; subst y'
      exact m
  obtain ⟨q,gq,_,eq,_⟩ := quotientMap H tw lad ha (.inr rfl) la.1
  obtain ⟨f,gf,ef⟩ := chain H hF' gq
  have ker (D U : V) (DX : D ∈ X) (UX : U ∈ X) : kernel f D U ↔ TopAgreement F' a D U := by
    obtain ⟨x,dx⟩ := total hF' DX
    obtain ⟨y,uy⟩ := total hF' UX
    refine (show kernel f D U ↔ kernel q x y from ⟨?_,?_⟩).trans
      ((eq x y (typed hF' dx).2 (typed hF' uy).2).trans (compare D U x y dx uy))
    · rintro ⟨V',dV,uV⟩
      obtain ⟨x',dx',qV⟩ := (ef D V').mp dV
      obtain ⟨y',uy',rV⟩ := (ef U V').mp uV
      exact ⟨V',(unique hF' dx' dx) ▸ qV,(unique hF' uy' uy) ▸ rV⟩
    · rintro ⟨V',qV,rV⟩
      exact ⟨V',(ef D V').mpr ⟨x,dx,qV⟩,(ef U V').mpr ⟨y,uy,rV⟩⟩
  obtain ⟨e,ge,ee⟩ := descend H ⟨Y,fun _ => Iff.rfl⟩ qp.1 qp.2.1 gf (by
    intro D U h
    obtain ⟨Z,dZ,uZ⟩ := h
    have DX := (typed qp.1 dZ).1
    have UX := (typed qp.1 uZ).1
    exact (ker D U DX UX).mpr ((qp.2.2 D U DX UX).mp ⟨Z,dZ,uZ⟩))
  refine ⟨e,ge,?_⟩
  intro Z V' q' zq vq
  obtain ⟨D,dZ,df⟩ := (ee Z q').mp zq
  obtain ⟨U,uV,uf⟩ := (ee V' q').mp vq
  have DX := (typed qp.1 dZ).1
  have UX := (typed qp.1 uV).1
  exact (kerEq qp.1 dZ uV).mp ((qp.2.2 D U DX UX).mpr
    ((ker D U DX UX).mp ⟨q',df,uf⟩))

end IU4102.Native
