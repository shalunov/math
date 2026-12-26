import IU4103Parity
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}
variable {A X Y O P I : V}

def appendAt (h k y r : V) := ∀ p, p ∈ r ↔ p ∈ h ∨ pair p k y
def appendAtF (h k y r : Nat) : F :=
  (.all (iffF (.mem 0 (r+1)) (alt (.mem 0 (h+1)) (pairF 0 (k+1) (y+1)))))

theorem appendAtS (env : Nat → V) (h k y r : Nat) :
    sat (appendAtF h k y r) env ↔ appendAt (env h) (env k) (env y) (env r) := by
  simp only [appendAtF,appendAt,sat,iffS,orS,pairS,push]


theorem appendExists (H : ZF V) (h k y : V) : ∃ r, appendAt h k y r := by
  obtain ⟨p,e⟩ := pairExists H k y
  obtain ⟨r,u⟩ := adjunction H h p
  exact ⟨r,fun x => (u x).trans (or_congr_right
    ⟨fun t => t.symm ▸ e,fun b' => pairEq H b' e⟩)⟩

theorem appendEq (H : ZF V) (a' : appendAt h k y r) (b' : appendAt h k y s) :
    r = s := ext H fun x => (a' x).trans (b' x).symm

theorem appendMaps (H : ZF V) (g : maps h k w) (sk : succ k i) (yw : y ∈ w)
    (a' : appendAt h k y r) : maps r i w := by
  have e (x z : V) : val r x z ↔ val h x z ∨ (x = k ∧ z = y) := by
    constructor
    · rintro ⟨p,pr,q⟩
      exact ((a' p).mp pr).elim (fun u => .inl ⟨p,u,q⟩) (fun u => .inr (pairInj q u))
    · rintro (⟨p,ph,u⟩|⟨rfl,rfl⟩)
      · exact ⟨p,(a' p).mpr (.inl ph),u⟩
      · obtain ⟨p,u⟩ := pairExists H x z
        exact ⟨p,(a' p).mpr (.inr u),u⟩
  constructor
  · intro p pr
    rcases (a' p).mp pr with ph|q
    · obtain ⟨x,z,xk,zw,u⟩ := g.1 p ph
      exact ⟨x,z,(sk x).mpr (.inl xk),zw,u⟩
    · exact ⟨k,y,succMem sk,yw,q⟩
  · intro x xi
    rcases (sk x).mp xi with xk|b'
    · obtain ⟨z,c'⟩ := g.2 x xk
      exact ⟨z,fun u => (e x u).trans ⟨fun a => a.elim (c' u).mp
        (fun b => (irr H k (b.1 ▸ xk)).elim), fun a => .inl ((c' u).mpr a)⟩⟩
    · subst x
      exact ⟨y,fun u => (e k u).trans ⟨fun a => a.elim
        (fun h' => (irr H k (typed g h').1).elim) And.right,fun u' => .inr ⟨rfl,u'⟩⟩⟩

theorem splitLast (H : ZF V) (g : maps r i w) (sk : succ k i) :
    ∃ h y, maps h k w ∧ y ∈ w ∧ appendAt h k y r := by
  obtain ⟨h,q⟩ := pastExists H r k
  obtain ⟨y,v⟩ := total g (succMem sk)
  refine ⟨h,y,pastMaps g (fun x xk => (sk x).mpr (.inl xk)) q,(typed g v).2,?_⟩
  intro p
  constructor
  · intro pr
    obtain ⟨x,z,xi,_,e⟩ := g.1 p pr
    rcases (sk x).mp xi with xk|b'
    · exact .inl ((q p).mpr ⟨pr,x,xk,z,e⟩)
    · subst x
      exact .inr (unique g (show val r k z from ⟨p,pr,e⟩) v ▸ e)
  · rintro (ph|e)
    · exact pastSub q _ ph
    · obtain ⟨x,xr,l⟩ := v
      exact pairEq H l e ▸ xr

theorem domEq (H : ZF V) (g : maps h i w) (f : maps h j w) : i = j := by
  have d {a b : V} (q : maps h a w) (t : maps h b w) : sub a b := by
    intro x xa
    obtain ⟨y,v⟩ := total q xa
    exact (typed t v).1
  exact subEq H (d g f) (d f g)

def node (w p : V) := ∃ h y, history w h ∧ y ∈ w ∧ pair p h y
def atNode (f n h y : V) := ∃ p, val f n p ∧ pair p h y
def child (x i h k y q : V) :=
  (succ x i ∧ ∃ z, succ y z ∧ pair q h z) ∨
  (∃ j, succ x j ∧ succ j i) ∧ ∃ r z, appendAt h k y r ∧ void z ∧ pair q r z
def branchStep (w d i g q : V) := ∃ n x h k y, val d n x ∧ atNode g n h y ∧
  maps h k w ∧ child x i h k y q

def nodeF (w p : Nat) : F :=
  (ex (ex (both (historyF (w+2) 1) (both (.mem 0 (w+2)) (pairF (p+2) 1 0)))))

theorem nodeS (env : Nat → V) (w p : Nat) :
    sat (nodeF w p) env ↔ node (env w) (env p) := by
  simp only [nodeF,node,exS,andS,historyS,sat,pairS,push]

def atNodeF (f n h y : Nat) : F :=
  (ex (both (valF (f+1) (n+1) 0) (pairF 0 (h+1) (y+1))))

theorem atNodeS (env : Nat → V) (f n h y : Nat) :
    sat (atNodeF f n h y) env ↔ atNode (env f) (env n) (env h) (env y) := by
  simp only [atNodeF,atNode,exS,andS,valS,pairS,push]

def childF (x i h k y q : Nat) : F :=
  (alt (both (succF x i) (ex (both (succF (y+1) 0) (pairF (q+1) (h+1) 0)))) (both (ex (both (succF (x+1) 0) (succF 0 (i+1)))) (ex (ex (both (appendAtF (h+2) (k+2) (y+2) 1) (both (voidF 0) (pairF (q+2) 1 0)))))))

theorem childS (env : Nat → V) (x i h k y q : Nat) :
    sat (childF x i h k y q) env ↔ child (env x) (env i) (env h) (env k) (env y) (env q) := by
  simp only [childF,child,orS,andS,succS,exS,pairS,appendAtS,voidS,push]

def branchStepF (w d i g q : Nat) : F :=
  (ex (ex (ex (ex (ex (both (valF (d+5) 4 3) (both (atNodeF (g+5) 4 2 0) (both (mapsF 2 1 (w+5)) (childF 3 (i+5) 2 1 0 (q+5))))))))))

theorem branchStepS (env : Nat → V) (w d i g q : Nat) :
    sat (branchStepF w d i g q) env ↔ branchStep (env w) (env d) (env i) (env g) (env q) := by
  simp only [branchStepF,branchStep,exS,andS,valS,atNodeS,mapsS,childS,push]

theorem nodesExist (H : ZF V) (ow : ord w) : internal (node w) := by
  obtain ⟨P,p⟩ := pairBound H w w
  obtain ⟨U,u⟩ := H.2.2.2.2.2.1 P
  obtain ⟨B,b'⟩ := pairBound H U w
  obtain ⟨D,d⟩ := sep H B (node w) (nodeF 1 0) (fun _ => w)
    (by intro; simp only [nodeS,push])
  refine ⟨D,fun x => (d x).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨h,y,⟨i,iw,f⟩,yw,e⟩
  refine b' h y x ((u h).mpr ?_) yw e
  intro q qh
  obtain ⟨j,z,ji,zw,k⟩ := f.1 _ qh
  exact p j z q (ow.1 _ iw _ ji) zw k

theorem atNodeInj (g : maps f i B) (a' : atNode f n h y) (b' : atNode f n k z) :
    h = k ∧ y = z := by
  obtain ⟨p,v,e⟩ := a'
  obtain ⟨q,u,m⟩ := b'
  exact pairInj e ((unique g u v) ▸ m)
end IU4103
