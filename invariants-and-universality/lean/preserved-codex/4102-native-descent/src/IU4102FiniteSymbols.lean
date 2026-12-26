import IU4102RankedRecord
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def ShortTuple (w X h : V) : Prop := ∃ n, n ∈ w ∧ maps h n X

def shortTupleF (w X h : Nat) : F :=
  ex (both (.mem 0 (w+1)) (mapsF (h+1) 0 (X+1)))

theorem shortTupleS (s : Nat → V) (w X h : Nat) :
    sat (shortTupleF w X h) s ↔ ShortTuple (s w) (s X) (s h) := by
  simp only [shortTupleF,ShortTuple,exS,andS,sat,mapsS,push]

theorem shortTupleCarrier (H : ZF V) {w X : V} (hw : omega w) : internal (ShortTuple w X) := by
  obtain ⟨P,eP⟩ := pairBound H w X
  obtain ⟨B,b⟩ := H.2.2.2.2.2.1 P
  obtain ⟨Y,y⟩ := sep H B (ShortTuple w X) (shortTupleF 1 2 0)
    (push w fun _ => X) (by intros; simp only [shortTupleS,push])
  refine ⟨Y,fun h => (y h).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨n,nw,gh⟩
  refine (b _).mpr fun p ph => ?_
  obtain ⟨k,x,kn,xX,px⟩ := gh.1 p ph
  exact eP k x p ((omegaOrd H hw).1 n nw k kn) xX px

def FiniteSymbol (w X p : V) : Prop :=
  ∃ m h, m ∈ w ∧ ShortTuple w X h ∧ pair p m h

def finiteSymbolF (w X p : Nat) : F :=
  ex (ex (both (.mem 1 (w+2)) (both (shortTupleF (w+2) (X+2) 0) (pairF (p+2) 1 0))))

theorem finiteSymbolS (s : Nat → V) (w X p : Nat) :
    sat (finiteSymbolF w X p) s ↔ FiniteSymbol (s w) (s X) (s p) := by
  simp only [finiteSymbolF,FiniteSymbol,exS,andS,sat,shortTupleS,pairS,push]

theorem finiteSymbolCarrier (H : ZF V) {w X : V} (hw : omega w) : internal (FiniteSymbol w X) := by
  obtain ⟨Y,y⟩ := shortTupleCarrier (X := X) H hw
  obtain ⟨P,eP⟩ := pairBound H w Y
  obtain ⟨Z,z⟩ := sep H P (FiniteSymbol w X) (finiteSymbolF 1 2 0)
    (push w fun _ => X) (by intros; simp only [finiteSymbolS,push])
  exact ⟨Z,fun p => (z p).trans (and_iff_right_of_imp fun ⟨m,h,mw,hh,mp⟩ => eP m h p mw ((y h).mpr hh) mp)⟩

def WordTranslation (I h t : V) : Prop :=
  ∀ k u, val t k u ↔ ∃ x, val h k x ∧ val I x u

def wordTranslationF (I h t : Nat) : F :=
  .all (.all (iffF (valF (t+2) 1 0) (ex (both (valF (h+3) 2 0) (valF (I+3) 0 1)))))

theorem wordTranslationS (s : Nat → V) (I h t : Nat) :
    sat (wordTranslationF I h t) s ↔ WordTranslation (s I) (s h) (s t) := by
  simp only [wordTranslationF,WordTranslation,sat,iffS,valS,exS,andS,push]

def SymbolWord (w X I p q : V) : Prop :=
  ∃ m h n t, pair p m h ∧ m ∈ w ∧ n ∈ w ∧ maps h n X ∧ maps t n w ∧
    WordTranslation I h t ∧ appendAt t n m q

def symbolWordF (w X I p q : Nat) : F :=
  ex <| ex <| ex <| ex <| both (pairF (p+4) 3 2) <| both (.mem 3 (w+4)) <|
    both (.mem 1 (w+4)) <| both (mapsF 2 1 (X+4)) <| both (mapsF 0 1 (w+4)) <|
      both (wordTranslationF (I+4) 2 0) (appendAtF 0 1 3 (q+4))

theorem symbolWordS (s : Nat → V) (w X I p q : Nat) :
    sat (symbolWordF w X I p q) s ↔ SymbolWord (s w) (s X) (s I) (s p) (s q) := by
  simp only [symbolWordF,SymbolWord,exS,andS,pairS,sat,mapsS,wordTranslationS,appendAtS,push]

theorem symbolWordTotal (H : ZF V) {w X I p : V} (hw : omega w) (gI : graph I (el X) (el w))
    (hp : FiniteSymbol w X p) :
    ∃ q, history w q ∧ ∀ q', SymbolWord w X I p q' ↔ q' = q := by
  obtain ⟨m,h,mw,⟨n,nw,gh⟩,ph⟩ := hp
  obtain ⟨t,gt,et⟩ := chain H gh gI
  obtain ⟨q,ap⟩ := appendExists H t n m
  obtain ⟨b,bw,sb⟩ := hw.1.2 n nw
  refine ⟨q,⟨b,bw,appendMaps H gt sb mw ap⟩,fun q' =>
    ⟨?_,fun e => ⟨m,h,n,t,ph,mw,nw,gh,gt,et,e.symm ▸ ap⟩⟩⟩
  rintro ⟨m',h',n',t',ph',_,_,gh',gt',et',ap'⟩
  obtain ⟨e,e'⟩ := pairInj ph' ph
  subst m'; subst h'
  have e := domEq H gh' gh
  subst n'
  have e := graphValUnique H gt' gt fun k u => (et' k u).trans (et k u).symm
  subst t'
  exact appendEq H ap' ap

theorem symbolWordInjective (H : ZF V) {w X I p p' q : V} (hw : omega w)
    (gI : graph I (el X) (el w)) (iI : inj I)
    (hq : SymbolWord w X I p q) (hq' : SymbolWord w X I p' q) : p = p' := by
  obtain ⟨m,h,n,t,ph,mw,nw,gh,gt,et,ap⟩ := hq
  obtain ⟨m',h',n',t',ph',mw',nw',gh',gt',et',ap'⟩ := hq'
  obtain ⟨b,_,sb⟩ := hw.1.2 n nw
  obtain ⟨b',_,sb'⟩ := hw.1.2 n' nw'
  have gq := appendMaps H gt sb mw ap
  have gq' := appendMaps H gt' sb' mw' ap'
  have e := domEq H gq' gq
  subst b'
  have e := succUniq H sb' sb
  subst n'
  have e := unique gq ((appendRead H ap').mpr (.inr ⟨rfl,rfl⟩))
    ((appendRead H ap).mpr (.inr ⟨rfl,rfl⟩))
  subst m'
  have e := pastUnique H (appendIsPast H gt' ap') (appendIsPast H gt ap)
  subst t'
  have e : h = h' := by
    apply graphValUnique H gh gh'
    intro k u
    constructor
    · intro ku
      obtain ⟨y,uy⟩ := total gI (typed gh ku).2
      obtain ⟨v,kv,vy⟩ := (et' k y).mp ((et k y).mpr ⟨u,ku,uy⟩)
      exact (iI v u y vy uy) ▸ kv
    · intro ku
      obtain ⟨y,uy⟩ := total gI (typed gh' ku).2
      obtain ⟨v,kv,vy⟩ := (et k y).mp ((et' k y).mpr ⟨u,ku,uy⟩)
      exact (iI v u y vy uy) ▸ kv
  subst h'
  exact pairEq H ph ph'

/-- Actual countability of *every* integer/finite-tuple symbol over
the same model-countable alphabet. This includes the empty tuple
and allows repetitions of every argument. -/
theorem actualFiniteSymbolsCountable (H : ZF V) {w X : V} (hw : omega w) (ad : AD w)
    (cnt : emb (el X) (el w)) : emb (FiniteSymbol w X) (el w) := by
  obtain ⟨I,gI,iI⟩ := cnt
  obtain ⟨J,gJ,iJ⟩ := historyIndex H hw ad
  obtain ⟨U,gU,eU⟩ := makeGraph H (finiteSymbolCarrier H hw) (SymbolWord w X I)
    (ex (both (pairF 1 2 0) (symbolWordF 3 4 5 2 0)))
    (push w (push X fun _ => I)) (by intros; simp only [exS,andS,pairS,symbolWordS,push])
    (by
      intro p q hp hq
      obtain ⟨t,ht,et⟩ := symbolWordTotal H hw gI hp
      exact ((et q).mp hq).symm ▸ ht)
    (by intro p hp; obtain ⟨q,_,e⟩ := symbolWordTotal H hw gI hp; exact ⟨q,e⟩)
  exact compose H ⟨U,gU,fun p q t pt qt => symbolWordInjective H hw gI iI
    ((eU p t).mp pt).2 ((eU q t).mp qt).2⟩ ⟨J,gJ,iJ⟩

end IU4102.Native
