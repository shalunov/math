import IU4102EvaluatedRawQuotient
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Physical address levels are disjoint across their fixed limit trees.
The omega-domain requirement is only imposed below the raw top. -/
structure SpacedLadders (w a L : V) : Prop where
  omegaSlots : ∀ l, l ∈ a → lim l → ∀ n, LadderDomain L l n ↔ n ∈ w
  noOverlap : ∀ l l' n n' i, l ∈ a → l' ∈ a →
    rel L l n i → rel L l' n' i → l = l' ∧ n = n'

/-- Enumerate precisely the physical words at the scheduled rank, not
the (possibly repeated) values assigned to these words. -/
structure PhysicalWordBijections (w a L W : V) : Prop where
  distinct : ∀ j e e', val W j e → val W j e' → e = e'
  slots : ∀ l n j ell, l ∈ a → rel L l n j → succ n ell →
    ∃ e, val W j e ∧ graph e (fun word => maps word ell w) (el w) ∧ onto e (el w) ∧ inj e

def ParentStem (w a L i r n q : V) : Prop :=
  ∃ l, l ∈ a ∧ n ∈ w ∧ q ∈ w ∧ succ q n ∧ rel L l n i ∧ rel L l q r

def parentStemF (w a L i r n q : Nat) : F :=
  ex (both (.mem 0 (a+1)) <| both (.mem (n+1) (w+1)) <| both (.mem (q+1) (w+1)) <|
    both (succF (q+1) (n+1)) <| both (relF (L+1) 0 (n+1) (i+1))
      (relF (L+1) 0 (q+1) (r+1)))

theorem parentStemS (s : Nat → V) (w a L i r n q : Nat) :
    sat (parentStemF w a L i r n q) s ↔ ParentStem (s w) (s a) (s L) (s i) (s r) (s n) (s q) := by
  simp only [parentStemF,ParentStem,exS,andS,sat,succS,relS,push]

def PhysicalParent (w a L W i k r m : V) : Prop :=
  ∃ n q t u e g, ParentStem w a L i r n q ∧ val W i e ∧ val e t k ∧
    past t n u ∧ val W r g ∧ val g u m

def physicalParentF (w a L W i k r m : Nat) : F :=
  ex (ex (ex (ex (ex (ex (both (parentStemF (w+6) (a+6) (L+6) (i+6) (r+6) 5 4) <|
    both (valF (W+6) (i+6) 1) <| both (valF 1 3 (k+6)) <| both (pastF 3 5 2) <|
    both (valF (W+6) (r+6) 0) (valF 0 2 (m+6))))))))

theorem physicalParentS (s : Nat → V) (w a L W i k r m : Nat) :
    sat (physicalParentF w a L W i k r m) s ↔
      PhysicalParent (s w) (s a) (s L) (s W) (s i) (s k) (s r) (s m) := by
  simp only [physicalParentF,PhysicalParent,exS,andS,parentStemS,valS,pastS,push]

theorem ladderStrict {w a L l n n' i r : V} (lad : ladder w a L)
    (ni : rel L l n i) (nr : rel L l n' r) (h : n' ∈ n) : r ∈ i := by
  obtain ⟨f,lf,vi⟩ := ni
  obtain ⟨g,lg,vr⟩ := nr
  have fg := unique lad.1 lf lg
  subst g
  rcases lad.2 l f lf with e|e
  · have x := unique e.1 vi (e.2 n (typed e.1 vi).1)
    have y := unique e.1 vr (e.2 n' (typed e.1 vr).1)
    exact x.symm ▸ y.symm ▸ h
  · exact e.2.1 n' n r i vr vi h

theorem physicalParentTyped (_H : ZF V) {w a L W i j k r m : V} (hw : omega w)
    (lad : ladder w a L) (bank : PhysicalWordBijections w a L W)
    (sj : succ j i) (p : PhysicalParent w a L W i k r m) : k ∈ w ∧ le r j ∧ m ∈ w := by
  obtain ⟨n,q,t,u,e,g,⟨l,la,nw,_,sq,ni,nr⟩,ve,tk,_,vg,um⟩ := p
  obtain ⟨b,_,sb⟩ := hw.1.2 n nw
  obtain ⟨e',ve',re,_,_⟩ := bank.slots l n i b la ni sb
  obtain ⟨g',vg',rg,_,_⟩ := bank.slots l q r n la nr sq
  have ee := bank.distinct i e' e ve' ve
  have gg := bank.distinct r g' g vg' vg
  subst e'; subst g'
  exact ⟨(typed re tk).2,(sj r).mp (ladderStrict lad ni nr ((sq q).mpr (.inr rfl))),
    (typed rg um).2⟩

theorem physicalParentUnique (H : ZF V) {w a L W i k r m r' m' : V} (hw : omega w)
    (lad : ladder w a L) (space : SpacedLadders w a L) (bank : PhysicalWordBijections w a L W)
    (p : PhysicalParent w a L W i k r m) (p' : PhysicalParent w a L W i k r' m') :
    r = r' ∧ m = m' := by
  obtain ⟨n,q,t,u,e,g,⟨l,la,nw,_,sq,ni,nr⟩,ve,tk,tu,vg,um⟩ := p
  obtain ⟨n',q',t',u',e',g',⟨l',la',_,_,sq',ni',nr'⟩,ve',tk',tu',vg',um'⟩ := p'
  obtain ⟨ll,nn⟩ := space.noOverlap l' l n' n i la' la ni' ni
  subst l'; subst n'
  have qq := succUniq H sq' sq
  subst q'
  have rr := ladderRankUnique lad nr' nr
  subst r'
  have ee := bank.distinct i e' e ve' ve
  have gg := bank.distinct r g' g vg' vg
  subst e'; subst g'
  obtain ⟨b,_,sb⟩ := hw.1.2 n nw
  obtain ⟨f,vf,_,_,inh⟩ := bank.slots l n i b la ni sb
  obtain ⟨g0,vg0,rg,_,_⟩ := bank.slots l q r n la nr sq
  have ef := bank.distinct i f e vf ve
  have eg := bank.distinct r g0 g vg0 vg
  subst f; subst g0
  have tt := inh t' t k tk' tk
  subst t'
  have uu := pastUnique H tu' tu
  subst u'
  exact ⟨rfl,unique rg um um'⟩

/-- Every non-root addressed physical slot has its literal truncated-word
parent. No extra parent exists when no genuine positive-depth coordinate
exists; follows directly from the mutually disjoint physical stem. -/
theorem physicalParentAtChild (H : ZF V) {w a L W i l n q k r : V} (hw : omega w)
    (bank : PhysicalWordBijections w a L W) (la : l ∈ a) (nw : n ∈ w)
    (qw : q ∈ w) (sq : succ q n) (ni : rel L l n i) (nr : rel L l q r) (kw : k ∈ w) :
    ∃ m, PhysicalParent w a L W i k r m := by
  obtain ⟨b,bw,sb⟩ := hw.1.2 n nw
  obtain ⟨e,ve,ge,ontoE,_⟩ := bank.slots l n i b la ni sb
  obtain ⟨g,vg,gg,_,_⟩ := bank.slots l q r n la nr sq
  obtain ⟨t,tk⟩ := ontoE k kw
  obtain ⟨u,tu⟩ := pastExists H t n
  have nt : n ∈ b := (sb n).mpr (.inr rfl)
  have mu := pastMaps (typed ge tk).1 ((omegaOrd H hw).2 b bw n nt) tu
  obtain ⟨m,um⟩ := total gg mu
  exact ⟨m,n,q,t,u,e,g,⟨l,la,nw,qw,sq,ni,nr⟩,ve,tk,tu,vg,um⟩

end IU4102.Native
