import IU4103Optimum
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}
variable {A X Y O P I : V}

theorem stepInduction (H : ZF V) (hw : omega w) (P : V → Prop) (p : F) (s : Nat → V)
    (ev : ∀ i, sat p (push i s) ↔ P i)
    (zero : ∀ i, i ∈ w → void i → P i)
    (step : ∀ i j, i ∈ w → j ∈ w → succ i j → P i → P j) : ∀ i, i ∈ w → P i := by
  obtain ⟨D,d⟩ := sep H w P p s ev
  have ind : induct D := by
    constructor
    · obtain ⟨z,zw,zv⟩ := hw.1.1
      exact ⟨z,(d z).mpr ⟨zw,zero z zw zv⟩,zv⟩
    · intro i hi
      obtain ⟨iw,ih⟩ := (d i).mp hi
      obtain ⟨j,jw,e⟩ := hw.1.2 i iw
      exact ⟨j,(d j).mpr ⟨jw,step i j iw jw e ih⟩,e⟩
  exact fun i iw => ((d i).mp (hw.2 D ind i iw)).2

theorem omegaOrd (H : ZF V) (hw : omega w) : ord w := by
  refine ⟨stepInduction H hw (fun i => sub i w) (subF 0 1) (fun _ => w)
    (by intro; simp only [subS,push]) (fun _ _ vi _ h => (vi _ h).elim) ?_,
    fun i iw => (omegaMembers H hw i iw).1⟩
  intro i j iw _ s k x h
  exact ((s x).mp h).elim (k x) (fun e => e.symm ▸ iw)

theorem natCases (H : ZF V) (hw : omega w) : ∀ i, i ∈ w → void i ∨ ∃ j, j ∈ w ∧ succ j i :=
  stepInduction H hw _ (alt (voidF 0) (ex (both (.mem 0 2) (succF 0 1)))) (fun _ => w)
    (by intro; simp only [orS,voidS,exS,andS,sat,succS,push])
    (fun _ _ v => .inl v) (fun i _ iw _ s _ => .inr ⟨i,iw,s⟩)

theorem succMem (s : succ i j) : i ∈ j := (s i).mpr (.inr rfl)
theorem succEq (H : ZF V) (s : succ i j) (r : succ i k) : j = k :=
  ext H fun x => (s x).trans (r x).symm
theorem predEq (H : ZF V) (s : succ i k) (r : succ j k) : i = j :=
  antisymm H ((r i).mp (succMem s)) ((s j).mp (succMem r))
theorem succLt (H : ZF V) (oj : ord j) (s : succ i k) (ij : i ∈ j) : le k j :=
  leSub H (succOrd (ordMember oj ij) s) oj fun x h =>
    ((s x).mp h).elim (oj.1 i ij x) (fun e => e.symm ▸ ij)

def maps (f a b : V) := graph f (el a) (el b)
def past (r i h : V) := ∀ p, p ∈ h ↔ p ∈ r ∧ ∃ k, k ∈ i ∧ grade p k
def history (w h : V) := ∃ i, i ∈ w ∧ maps h i w
def strategy (w s : V) := graph s (history w) (el w)

def mapsF (f a b : Nat) : F :=
  (both (.all (.imp (.mem 0 (f+1)) (ex (ex (both (.mem 1 (a+3)) (both (.mem 0 (b+3)) (pairF 2 1 0))))))) (.all (.imp (.mem 0 (a+1)) (ex (.all (iffF (valF (f+3) 2 0) (.eq 0 1)))))))

theorem mapsS (env : Nat → V) (f a b : Nat) :
    sat (mapsF f a b) env ↔ maps (env f) (env a) (env b) := by
  simp only [mapsF,maps,graph,el,andS,sat,exS,pairS,iffS,valS,push]

def pastF (r i h : Nat) : F :=
  (.all (iffF (.mem 0 (h+1)) (both (.mem 0 (r+1)) (ex (both (.mem 0 (i+2)) (gradeF 1 0))))))

theorem pastS (env : Nat → V) (r i h : Nat) :
    sat (pastF r i h) env ↔ past (env r) (env i) (env h) := by
  simp only [pastF,past,sat,iffS,andS,exS,gradeS,push]

def historyF (w h : Nat) : F :=
  (ex (both (.mem 0 (w+1)) (mapsF (h+1) 0 (w+1))))

theorem historyS (env : Nat → V) (w h : Nat) :
    sat (historyF w h) env ↔ history (env w) (env h) := by
  simp only [historyF,history,exS,andS,sat,mapsS,push]


theorem pastExists (H : ZF V) (r i : V) : ∃ h, past r i h :=
  sep H r (fun p => ∃ k, k ∈ i ∧ grade p k) (ex (both (.mem 0 2) (gradeF 1 0)))
    (fun _ => i) (by intro; simp only [exS,andS,sat,gradeS,push])

theorem pastSub (p : past r i h) : sub h r := fun x hx => ((p x).mp hx).1
theorem valSub (s : sub h r) (v : val h i x) : val r i x := by
  obtain ⟨p,hp,k⟩ := v
  exact ⟨p,s p hp,k⟩

theorem valPast (p : past r i h) : val h k x ↔ k ∈ i ∧ val r k x := by
  constructor
  · rintro ⟨z,hz,a⟩
    obtain ⟨rz,l,li,t,b⟩ := (p z).mp hz
    exact ⟨(pairInj b a).1 ▸ li,z,rz,a⟩
  · rintro ⟨ki,z,rz,b⟩
    exact ⟨z,(p z).mpr ⟨rz,k,ki,x,b⟩,b⟩

theorem pastMaps (g : maps r a b) (s : sub i a) (p : past r i h) : maps h i b := by
  constructor
  · intro z hz
    obtain ⟨zr,k,ki,x,e⟩ := (p z).mp hz
    exact ⟨k,x,ki,(typed g (show val r k x from ⟨z,zr,e⟩)).2,e⟩
  · intro x hx
    obtain ⟨y,e⟩ := g.2 x (s x hx)
    exact ⟨y,fun z => (valPast p).trans ((and_iff_right hx).trans (e z))⟩

theorem pastEq (H : ZF V) (g : maps r a b) (f : maps h i b) (s : sub h r) :
    past r i h := by
  intro p
  constructor
  · intro hp
    obtain ⟨x,y,ix,_,e⟩ := f.1 p hp
    exact ⟨s p hp,x,ix,y,e⟩
  · rintro ⟨pr,x,ix,y,e⟩
    obtain ⟨u,v⟩ := total f ix
    have a' := unique g (valSub s v) (show val r x y from ⟨p,pr,e⟩)
    subst u
    obtain ⟨q,hq,d⟩ := v
    exact pairEq H d e ▸ hq

theorem pastUnique (H : ZF V) (p : past r i h) (q : past r i k) : h = k :=
  ext H fun x => (p x).trans (q x).symm

theorem graphSpace (H : ZF V) (a b : V) : internal (fun g => maps g a b) := by
  obtain ⟨D,d⟩ := pairBound H a b
  obtain ⟨U,u⟩ := H.2.2.2.2.2.1 D
  obtain ⟨A,e⟩ := sep H U (fun g => maps g a b) (mapsF 0 1 2)
    (push a (fun _ => b)) (by intro; simp only [mapsS,push])
  refine ⟨A,fun g => (e g).trans (and_iff_right_of_imp ?_)⟩
  intro h
  apply (u g).mpr
  intro p hp
  obtain ⟨x,y,xa,yb,k⟩ := h.1 p hp
  exact d x y p xa yb k
end IU4103
