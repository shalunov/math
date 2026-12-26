import IU4102WholePrefixDictionary
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def RelativeLimitDigit (F' L u f n m : V) : Prop :=
  ∃ i x p, rel L u n i ∧ val f n x ∧ pair p i x ∧ val F' p m

def relativeLimitDigitF (F' L u f n m : Nat) : F :=
  ex <| ex <| ex <| both (relF (L+3) (u+3) (n+3) 2) <|
    both (valF (f+3) (n+3) 1) <| both (pairF 0 2 1) (valF (F'+3) 0 (m+3))

theorem relativeLimitDigitS (s : Nat → V) (F' L u f n m : Nat) :
    sat (relativeLimitDigitF F' L u f n m) s ↔ RelativeLimitDigit
      (s F') (s L) (s u) (s f) (s n) (s m) := by
  simp only [relativeLimitDigitF,RelativeLimitDigit,exS,andS,relS,valS,pairS,push]

def RelativeLimitReal (w F' L u f r : V) : Prop :=
  maps r w w ∧ ∀ n m, val r n m ↔ n ∈ w ∧ RelativeLimitDigit F' L u f n m

theorem relativeLimitReal (H : ZF V) {w a L C E Q u f F' J₀ : V}
    (lad : ladder w a L) (tw : tower w a L C E Q) (ua : le u a) (lu : lim u)
    (dom : ∀ n, LadderDomain L u n ↔ n ∈ w)
    (dict : graph F' (OccurrenceDomain C E J₀ u) (el w))
    (cf : row C u f)
    (cover : ∀ n i x, rel L u n i → val f n x → ∃ p m, pair p i x ∧ val F' p m) :
    ∃ r, RelativeLimitReal w F' L u f r := by
  have gr := ((limitDiagramRow tw ua lu f).mp cf).1
  exact makeGraph (A := el w) (B := el w) H ⟨w,fun _ => Iff.rfl⟩ (RelativeLimitDigit F' L u f)
    (ex (both (pairF 1 2 0) (relativeLimitDigitF 3 4 5 6 2 0)))
    (push F' (push L (push u fun _ => f)))
    (by intros; simp only [exS,andS,pairS,relativeLimitDigitS,push])
    (by rintro _ _ _ ⟨_,_,_,_,_,_,v⟩; exact (typed dict v).2)
    (by
      intro n nw
      obtain ⟨i,ni⟩ := (dom n).mpr nw
      obtain ⟨x,nx⟩ := total gr (show LadderDomain L u n from ⟨i,ni⟩)
      obtain ⟨p,m,px,pm⟩ := cover n i x ni nx
      refine ⟨m,fun j => ⟨?_,fun e => ⟨i,x,p,ni,nx,px,e.symm ▸ pm⟩⟩⟩
      rintro ⟨i',x',p',ni',nx',px',pj⟩
      have e := ladderRankUnique lad ni' ni
      subst i'
      have e := unique gr nx' nx
      subst x'
      have e := pairEq H px' px
      subst p'
      exact unique dict pj pm)

theorem relativeLimitReflect (H : ZF V) {w a L C E Q u f g F' r s : V}
    (lad : ladder w a L) (tw : tower w a L C E Q) (ua : le u a) (lu : lim u)
    (dom : ∀ n, LadderDomain L u n ↔ n ∈ w)
    (dictKernel : ∀ i x y p q n m, pair p i x → pair q i y →
      val F' p n → val F' q m → (n = m ↔ rel E i x y))
    (cf : row C u f) (cg : row C u g)
    (rr : RelativeLimitReal w F' L u f r) (rs : RelativeLimitReal w F' L u g s) :
    r = s ↔ rel E u f g := by
  have gf := ((limitDiagramRow tw ua lu f).mp cf).1
  have gg := ((limitDiagramRow tw ua lu g).mp cg).1
  constructor
  · intro e
    refine (relSame H tw ua).mpr ⟨cf,cg,.inr (.inr ⟨lu,?_⟩)⟩
    intro n i x y ni nx ny
    have nw := (dom n).mp ⟨i,ni⟩
    obtain ⟨m,nm⟩ := total rr.1 nw
    obtain ⟨_,i',x',p,ni',nx',px,pm⟩ := (rr.2 n m).mp nm
    obtain ⟨_,i'',y',q,ni'',ny',qy,qm⟩ := (rs.2 n m).mp (e ▸ nm)
    have ie := ladderRankUnique lad ni' ni
    have ie' := ladderRankUnique lad ni'' ni
    have xe := unique gf nx' nx
    have ye := unique gg ny' ny
    subst i'; subst i''; subst x'; subst y'
    exact (dictKernel i x y p q m m px qy pm qm).mp rfl
  · intro h
    have exactLimit : ∀ n i x y, rel L u n i → val f n x → val g n y → rel E i x y := by
      rcases ((relSame H tw ua).mp h).2.2 with ⟨v,_⟩|⟨j,j',_,_⟩|⟨_,en⟩
      · exact (lu.1 v).elim
      · exact (lu.2 ⟨j,j'⟩).elim
      · exact en
    have step (n m m' : V) (nm : val r n m) (nm' : val s n m') : m = m' := by
      obtain ⟨_,i,x,p,ni,nx,px,pm⟩ := (rr.2 n m).mp nm
      obtain ⟨_,j,y,q,nj,ny,qy,qm'⟩ := (rs.2 n m').mp nm'
      have ij := ladderRankUnique lad nj ni
      subst j
      exact (dictKernel i x y p q m m' px qy pm qm').mpr (exactLimit n i x y ni nx ny)
    apply graphValUnique H rr.1 rs.1
    intro n m
    constructor
    · intro nm
      obtain ⟨m',nm'⟩ := total rs.1 (typed rr.1 nm).1
      exact (step n m m' nm nm').symm ▸ nm'
    · intro nm
      obtain ⟨m',nm'⟩ := total rr.1 (typed rs.1 nm).1
      exact (step n m' m nm' nm) ▸ nm'

/-- At a nonzero limit cut, the literal physical paths in the first free
roster have a Baire-real comparison inside the model. All old labels are
read through the same first-occurrence dictionary for the entire prefix
class, not through fresh choice of a good prefix. -/
theorem pathRebasedAtLimit (H : ZF V) {w a L C E Q W X B R u D₀ J₀ D J h d path F' : V}
    (lad : ladder w a L) (tw : tower w a L C E Q) (ua : le u a) (lu : lim u)
    (dom : ∀ n, LadderDomain L u n ↔ n ∈ w)
    (dict : graph F' (OccurrenceDomain C E J₀ u) (el w))
    (coverage : ∀ D J i f k x, D ∈ X → meet R u D₀ D → val B D J →
      i ∈ u → val J i f → val f k x → ∃ p n, pair p i x ∧ val F' p n)
    (DX : D ∈ X) (same : meet R u D₀ D) (DJ : val B D J) (jh : past J u h)
    (cd : row C u d) (p : PathOutput w L W h u path d) :
    ∃ real, RelativeLimitReal w F' L u d real := by
  refine relativeLimitReal H lad tw ua lu dom dict cd ?_
  intro n i x ni nx
  obtain ⟨_,j,_,_,g,k,nj,_,_,_,hg,gx⟩ := (p.2 n x).mp nx
  have e := ladderRankUnique lad nj ni
  subst j
  exact coverage D J i g k x DX same DJ (ladderRankBelow lad ni) ((valPast jh).mp hg).2 gx

/-- The actual first free rank at a nonzero limit is smooth across the
entire raw prefix class, with one fixed dictionary and literal Baire
codes, independently of the representative at the current rank. -/
theorem actualRelativeLimitBase (H : ZF V) {w a L C E Q W A G K M P X B R u D₀ J₀ : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (hB : fam B (el X))
    (eB : ∀ D J, val B D J ↔ D ∈ X ∧ RawEvaluation w C a L W A G K M P D J)
    (cut : ∀ D E', D ∈ X → E' ∈ X →
      (meet R u D E' ↔ ∀ i, i ∈ u → EvaluatedMatch B E i D E'))
    (ua : u ∈ a) (lu : lim u) (dom : ∀ n, LadderDomain L u n ↔ n ∈ w)
    (j₀ : val B D₀ J₀) :
    ∃ F', graph F' (OccurrenceDomain C E J₀ u) (el w) ∧
      (∀ D J f k d, D ∈ X → meet R u D₀ D → val B D J → val J u f → val f k d →
        ∃ real, RelativeLimitReal w F' L u d real) ∧
      ∀ d d' x y, row C u d → row C u d' →
        RelativeLimitReal w F' L u d x → RelativeLimitReal w F' L u d' y →
        (x = y ↔ rel E u d d') := by
  obtain ⟨F',dict,cover,dk⟩ := wholePrefixDictionary H hw ha lad tw hB eB cut (.inl ua) j₀
  refine ⟨F',dict,?_,fun _ _ _ _ => relativeLimitReflect H lad tw (.inl ua) lu dom dk⟩
  intro D J f k d DX same DJ uf kd
  have ev := ((eB D J).mp DJ).2
  obtain ⟨R',r,g,step⟩ := ev.2 u f ua uf
  rcases step with ⟨e,_⟩|⟨_,⟨uu,_⟩|⟨j,sj,_⟩|⟨_,ps,_,rp⟩⟩
  · exact (noSelfMem H a (e ▸ ua)).elim
  · exact (lu.1 uu).elim
  · exact (lu.2 ⟨j,sj⟩).elim
  · obtain ⟨_,p,_,po⟩ := (rp.2 k d).mp kd
    exact pathRebasedAtLimit H lad tw (.inl ua) lu dom dict cover DX same DJ r (typed g kd).2 po

end IU4102.Native
