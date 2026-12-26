import IU4102InternalBernstein
import IU4103First
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem historyCarrier (H : ZF V) {w : V} (hw : omega w) : internal (history w) := by
  obtain ⟨P,p⟩ := pairBound H w w
  obtain ⟨B,b⟩ := H.2.2.2.2.2.1 P
  obtain ⟨Y,y⟩ := sep H B (history w) (historyF 1 0) (fun _ => w)
    (by intro; simp only [historyS,push])
  refine ⟨Y,fun g => (y g).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,iw,gi⟩
  refine (b g).mpr ?_
  intro v hv
  obtain ⟨k,c,ki,cw,kc⟩ := gi.1 v hv
  exact p k c v ((omegaOrd H hw).1 i iw k ki) cw kc

theorem historyIndex (H : ZF V) {w : V} (hw : omega w) (ad : AD w) :
    ∃ J, graph J (history w) (el w) ∧ inj J := by
  obtain ⟨z,zw,zv⟩ := hw.1.1
  obtain ⟨t,_,trn,_,_⟩ := ad z (fun r h => (zv r h).elim)
  obtain ⟨f,B,gf,cat⟩ := enumerateNodes H hw trn
  obtain ⟨X,hX⟩ := historyCarrier H hw
  obtain ⟨J,hJ,iJ⟩ := injectIndex (X := X) H (omegaOrd H hw)
    (fun word n => atNode f n word z) (atNodeF 2 0 1 3) (push f fun _ => z)
    (by intros; simp only [atNodeS,push])
    (by
      intro x xX
      obtain ⟨n,p,np,h⟩ := cat x z ((hX x).mp xX) zw
      exact ⟨n,(typed gf np).1,p,np,h⟩)
    (fun _ _ _ _ _ _ p q => (atNodeInj gf p q).1)
  have eq : el X = history w := funext fun x => propext (hX x)
  exact ⟨J,eq ▸ hJ,iJ⟩

def ConstantWordMap (w ell f : V) : Prop :=
  ∀ p, p ∈ f ↔ ∃ n h, n ∈ w ∧ pair p n h ∧ ConstantRead ell n h

def constantWordMapF (w ell f : Nat) : F :=
  .all (iffF (.mem 0 (f+1)) (ex (ex (both (.mem 1 (w+3))
    (both (pairF 2 1 0) (constantReadF (ell+3) 1 0))))))

theorem constantWordMapS (s : Nat → V) (w ell f : Nat) :
    sat (constantWordMapF w ell f) s ↔ ConstantWordMap (s w) (s ell) (s f) := by
  simp only [constantWordMapF,ConstantWordMap,sat,iffS,exS,andS,pairS,constantReadS,push]

theorem constantWordMapExists (H : ZF V) {w ell X : V}
    (spec : ∀ t, t ∈ X ↔ maps t ell w) (pos : ¬ void ell) :
    ∃ f, maps f w X ∧ inj f ∧ ConstantWordMap w ell f := by
  obtain ⟨f,gf,ef⟩ := makeGraph (A := el w) (B := el X) H ⟨w,fun _ => Iff.rfl⟩
    (ConstantRead ell) (ex (both (pairF 1 2 0) (constantReadF 3 2 0))) (fun _ => ell)
    (by intros; simp only [exS,andS,pairS,constantReadS,push])
    (fun _ y nw h => (spec y).mpr (constantReadType h nw)) (fun n _ => constantReadExists H ell n)
  refine ⟨f,gf,?_,?_⟩
  · intro n k x nx kx
    have h : ∃ j, j ∈ ell := Classical.byContradiction fun e => pos (fun j j' => e ⟨j,j'⟩)
    obtain ⟨j,j'⟩ := h
    have nx' := ((ef n x).mp nx).2
    have kx' := ((ef k x).mp kx).2
    exact unique nx'.1 (nx'.2 j j') (kx'.2 j j')
  · intro p
    constructor
    · intro hp
      obtain ⟨n,h,nw,_,pn⟩ := gf.1 p hp
      exact ⟨n,h,nw,pn,((ef n h).mp ⟨p,hp,pn⟩).2⟩
    · rintro ⟨n,h,nw,pn,v⟩
      obtain ⟨q,hq,hp⟩ := (ef n h).mpr ⟨nw,v⟩
      exact (pairEq H hp pn) ▸ hq

def WordIndexCut (X J g : V) : Prop :=
  ∀ p, p ∈ g ↔ ∃ x n, x ∈ X ∧ pair p x n ∧ val J x n

def wordIndexCutF (X J g : Nat) : F :=
  .all (iffF (.mem 0 (g+1)) (ex (ex (both (.mem 1 (X+3))
    (both (pairF 2 1 0) (valF (J+3) 1 0))))))

theorem wordIndexCutS (s : Nat → V) (X J g : Nat) :
    sat (wordIndexCutF X J g) s ↔ WordIndexCut (s X) (s J) (s g) := by
  simp only [wordIndexCutF,WordIndexCut,sat,iffS,exS,andS,pairS,valS,push]

theorem wordIndexCutExists (H : ZF V) {w ell X J : V} (lw : ell ∈ w)
    (spec : ∀ t, t ∈ X ↔ maps t ell w) (j : graph J (history w) (el w)) (ij : inj J) :
    ∃ g, maps g X w ∧ inj g ∧ WordIndexCut X J g := by
  obtain ⟨g,hg,eg⟩ := makeGraph (A := el X) (B := el w) H ⟨X,fun _ => Iff.rfl⟩
    (val J) (ex (both (pairF 1 2 0) (valF 3 2 0))) (fun _ => J)
    (by intros; simp only [exS,andS,pairS,valS,push])
    (fun _ _ _ v => (typed j v).2)
    (fun x hx => j.2 x ⟨ell,lw,(spec x).mp hx⟩)
  refine ⟨g,hg,fun x y n xn yn => ij x y n ((eg x n).mp xn).2 ((eg y n).mp yn).2,?_⟩
  intro p
  constructor
  · intro hp
    obtain ⟨x,n,hx,_,pa⟩ := hg.1 p hp
    exact ⟨x,n,hx,pa,((eg x n).mp ⟨p,hp,pa⟩).2⟩
  · rintro ⟨x,n,hx,p',v⟩
    obtain ⟨q,hq,pq⟩ := (eg x n).mpr ⟨hx,v⟩
    exact (pairEq H pq p') ▸ hq

def WordSet (w ell X : V) : Prop := ∀ t, t ∈ X ↔ maps t ell w

def wordSetF (w ell X : Nat) : F :=
  .all (iffF (.mem 0 (X+1)) (mapsF 0 (ell+1) (w+1)))

theorem wordSetS (s : Nat → V) (w ell X : Nat) :
    sat (wordSetF w ell X) s ↔ WordSet (s w) (s ell) (s X) := by
  simp only [wordSetF,WordSet,sat,iffS,mapsS,push]

def BernsteinGraph (X f g b : V) : Prop :=
  ∀ p, p ∈ b ↔ ∃ x n, x ∈ X ∧ pair p x n ∧ BernsteinValue X f g x n

def bernsteinGraphF (X f g b : Nat) : F :=
  .all (iffF (.mem 0 (b+1)) (ex (ex (both (.mem 1 (X+3))
    (both (pairF 2 1 0) (bernsteinValueF (X+3) (f+3) (g+3) 1 0))))))

theorem bernsteinGraphS (s : Nat → V) (X f g b : Nat) :
    sat (bernsteinGraphF X f g b) s ↔ BernsteinGraph (s X) (s f) (s g) (s b) := by
  simp only [bernsteinGraphF,BernsteinGraph,sat,iffS,exS,andS,pairS,bernsteinValueS,push]

def CanonicalWordSlots (w J ell b : V) : Prop :=
  ∃ X f g, WordSet w ell X ∧ ConstantWordMap w ell f ∧ WordIndexCut X J g ∧ BernsteinGraph X g f b

def canonicalWordSlotsF (w J ell b : Nat) : F :=
  ex (ex (ex (both (wordSetF (w+3) (ell+3) 2) <|
    both (constantWordMapF (w+3) (ell+3) 1) <| both (wordIndexCutF 2 (J+3) 0)
      (bernsteinGraphF 2 0 1 (b+3)))))

theorem canonicalWordSlotsS (s : Nat → V) (w J ell b : Nat) :
    sat (canonicalWordSlotsF w J ell b) s ↔ CanonicalWordSlots (s w) (s J) (s ell) (s b) := by
  simp only [canonicalWordSlotsF,CanonicalWordSlots,exS,andS,wordSetS,constantWordMapS,
    wordIndexCutS,bernsteinGraphS,push]

theorem canonicalWordSlotsExists (H : ZF V) {w J ell : V} (lw : ell ∈ w) (pos : ¬ void ell)
    (j : graph J (history w) (el w)) (ij : inj J) :
    ∃ b, graph b (fun t => maps t ell w) (el w) ∧ inj b ∧ onto b (el w) ∧
      ∀ b', CanonicalWordSlots w J ell b' ↔ b' = b := by
  obtain ⟨X,hX⟩ := graphSpace H ell w
  obtain ⟨f,hf,if',wf⟩ := constantWordMapExists H hX pos
  obtain ⟨g,hg,ig,wg⟩ := wordIndexCutExists H lw hX j ij
  obtain ⟨b,hb,ib,ob,eb⟩ := internalBernstein H hg if' hf ig
  have bg : BernsteinGraph X g f b := by
    intro p
    constructor
    · intro hp
      obtain ⟨x,n,xX,_,pn⟩ := hb.1 p hp
      exact ⟨x,n,xX,pn,((eb x n).mp ⟨p,hp,pn⟩).2⟩
    · rintro ⟨x,n,xX,pn,v⟩
      obtain ⟨q,hq,p'⟩ := (eb x n).mpr ⟨xX,v⟩
      exact (pairEq H p' pn) ▸ hq
  have domain : el X = (fun t => maps t ell w) := funext fun x => propext (hX x)
  refine ⟨b,domain ▸ hb,ib,ob,fun b' => ⟨?_,fun e => e.symm ▸ ⟨X,f,g,hX,wf,wg,bg⟩⟩⟩
  rintro ⟨Y,f',g',hY,rf,rg,rb⟩
  have eY := ext H fun v => (hY v).trans (hX v).symm
  have eF := ext H fun v => (rf v).trans (wf v).symm
  subst Y; subst f'
  have eG := ext H fun v => (rg v).trans (wg v).symm
  subst g'
  exact ext H fun v => (rb v).trans (bg v).symm

end IU4102.Native
