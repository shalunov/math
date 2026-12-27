import IU4102FreeRungs
import IU4102CrossRankRecursion
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def FreeLadderEntry (w L u f d b t : V) : Prop :=
  (b = d ∧ val L b t) ∨ (b ∈ d ∧ ∃ i, val f b i ∧ FreeRungs w L u i f b t)

def freeLadderEntryF (w L u f d b t : Nat) : F :=
  alt (both (.eq b d) (valF L b t)) (both (.mem b d)
    (ex (both (valF (f+1) (b+1) 0) (freeRungsF (w+1) (L+1) (u+1) 0 (f+1) (b+1) (t+1)))))

theorem freeLadderEntryS (s : Nat → V) (w L u f d b t : Nat) :
    sat (freeLadderEntryF w L u f d b t) s ↔
      FreeLadderEntry (s w) (s L) (s u) (s f) (s d) (s b) (s t) := by
  simp only [freeLadderEntryF,FreeLadderEntry,orS,andS,valS,sat,exS,freeRungsS,push]

structure FreeLadder (w a L u v d f S : V) : Prop where
  bounds : u ∈ v ∧ le v a ∧ le d a
  order : FreeOrder u v d f
  ladder' : ladder w d S
  slots : ∀ b, le b d → lim b → ∀ n, LadderDomain S b n ↔ n ∈ w
  top : ∀ n c, rel S d n c ↔ rel L d n c
  link : ∀ b i, val f b i → lim b → ∃ K, FreeRoute w L u i K ∧
    ∀ n c, rel S b n c ↔ n ∈ w ∧ FreeRung L i f K n c

theorem actualFreeLadder (H : ZF V) {w a L C E Q u v d f : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (uv : u ∈ v) (va : le v a) (od : ord d) (p : FreeOrder u v d f)
    (rungs : ∀ i n r, rel L i n r → ∃ j, succ j r)
    (dom : ∀ i, le i a → lim i → ∀ n, LadderDomain L i n ↔ n ∈ w) :
    ∃ S, FreeLadder w a L u v d f S := by
  have ov := leOrd ha va
  have da := leTrans ha (lengthLe H ov (show tail u v d from ⟨od,f,p.dom,p.onto,p.mono⟩)) va
  obtain ⟨L',_,_,_,l',_⟩ := actualInitialTower H ha da tw lad
  have actual {b i : V} (bi : val f b i) (lb : lim b) :=
    actualFreeRungs H hw ha lad tw uv va od p bi lb (rungs i)
      (dom i (.inl (subOfLe ha va i (typed p.dom bi).2.1)) (p.limit H ov od uv bi lb))
  obtain ⟨S,gs,es⟩ := codedGraph (T := fun _ => True) H (graphDomain H l'.1)
    (FreeLadderEntry w L u f d) (freeLadderEntryF 2 3 4 5 6 1 0)
    (push w (push L (push u (push f fun _ => d))))
    (by intros; simp only [freeLadderEntryS,push]) (by
      rintro b ⟨bd|eq,lb⟩
      · obtain ⟨i,bi⟩ := total p.dom bd
        obtain ⟨t,_,et⟩ := actual bi lb
        refine ⟨t,trivial,fun t' => ⟨?_,fun e => .inr ⟨bd,i,bi,(et t').mpr e⟩⟩⟩
        rintro (⟨e,_⟩|⟨_,i',bi',ft⟩)
        · exact (noSelfMem H d (e ▸ bd)).elim
        · exact (et t').mp ((unique p.dom bi' bi) ▸ ft)
      · subst b
        obtain ⟨t,dt⟩ := total lad.1 (x := d) ⟨da,lb⟩
        refine ⟨t,trivial,fun t' => ⟨?_,fun e => .inl ⟨rfl,e.symm ▸ dt⟩⟩⟩
        rintro (⟨_,dt'⟩|⟨dd,_⟩)
        · exact unique lad.1 dt' dt
        · exact (noSelfMem H d dd).elim)
  have incr {b t : V} (bt : val S b t) : IncreasingLadder w b t := by
    obtain ⟨⟨_,lb⟩,⟨rfl,bt'⟩|⟨_,i,bi,ft⟩⟩ := (es b t).mp bt
    · obtain ⟨gt,cof⟩ := ladderRun H hw ha lad da lb (rungs _) bt'
      exact ⟨gt,fun _ _ _ _ nx my nm => ladderStrict lad ⟨t,bt',my⟩ ⟨t,bt',nx⟩ nm,cof⟩
    · obtain ⟨t',inc,et⟩ := actual bi lb
      exact ((et t).mp ft).symm ▸ inc
  refine ⟨S,⟨uv,va,da⟩,p,⟨gs,?_⟩,?_,?_,?_⟩
  · intro b t bt
    have a' := incr bt
    exact .inr ⟨a'.maps,a'.strictly,a'.cofinal⟩
  · intro b bd lb n
    constructor
    · rintro ⟨r,t,bt,nr⟩
      exact (typed (incr bt).maps nr).1
    · intro nw
      obtain ⟨t,bt⟩ := total gs (x := b) ⟨bd,lb⟩
      obtain ⟨r,nr⟩ := total (incr bt).maps nw
      exact ⟨r,t,bt,nr⟩
  · intro n c
    constructor
    · rintro ⟨t,dt,nc⟩
      exact ⟨t,(((es d t).mp dt).2.resolve_right (fun e => noSelfMem H d e.1)).2,nc⟩
    · rintro ⟨t,dt,nc⟩
      exact ⟨t,(es d t).mpr ⟨⟨.inr rfl,(typed lad.1 dt).1.2⟩,.inl ⟨rfl,dt⟩⟩,nc⟩
  · intro b i bi lb
    have bd := (typed p.dom bi).1
    obtain ⟨t,bt⟩ := total gs (x := b) ⟨.inl bd,lb⟩
    obtain ⟨_,i',bi',ft⟩ := ((es b t).mp bt).2.resolve_left
      (fun e => noSelfMem H d (e.1 ▸ bd))
    have e := unique p.dom bi' bi
    subst i'
    obtain ⟨K,rt,_,et⟩ := ft
    refine ⟨K,rt,fun n c => Iff.trans ?_ (et n c)⟩
    exact ⟨fun ⟨t',bt',nc⟩ => (unique gs bt' bt) ▸ nc,fun nc => ⟨t,bt,nc⟩⟩

theorem FreeLadder.cross (H : ZF V) {w a L C E Q u v d f S C' E' Q' : V}
    (free : FreeLadder w a L u v d f S)
    (hw : omega w) (ha : ord a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q) (tw' : tower w d S C' E' Q') :
    ∃ m, CodeCrossMap C E C' E' d m := by
  have da := free.bounds.2.2
  have od := leOrd ha da
  obtain ⟨L₀,C₀,E₀,Q₀,l₀,t₀,_,cEq,eEq,_⟩ := actualInitialTower H ha da tw lad
  obtain ⟨I,hI,ii⟩ := cnt
  obtain ⟨I',rI⟩ := pastExists H I d
  have cnt' : emb (el d) (el w) :=
    ⟨I',pastMaps hI (subOfLe ha da) rI,fun x y n xn yn =>
      ii x y n ((valPast rI).mp xn).2 ((valPast rI).mp yn).2⟩
  obtain ⟨A,gA,tA⟩ := occupiedBank H hw od free.ladder' tw'
  obtain ⟨Plan,plan⟩ := actualCoordinatePlanBank H hw od l₀ free.ladder' tw' cnt'
  obtain ⟨F₀,g₀,read⟩ := actualCrossRankRecursion H hw od l₀ free.ladder' t₀ tw' gA tA plan
  obtain ⟨m,dm⟩ := total g₀ (show le d d from .inr rfl)
  have mr := read d m dm
  have ce : row C₀ d = row C d := funext fun x => propext (cEq d x (.inr rfl))
  exact ⟨m,ce ▸ mr.graph,fun x y s t xs yt =>
    (mr.reflects x y s t xs yt).trans (eEq d x y (.inr rfl))⟩

end IU4102.Native
