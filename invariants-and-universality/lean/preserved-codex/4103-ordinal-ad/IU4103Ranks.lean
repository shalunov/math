import IU4103Opposition
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}
variable {A X Y O P I : V}
variable {o β κ γ : V}

def injects (X β : V) := emb (el X) (el β)
def injectsF (X β : Nat) : F :=
  (ex (both (mapsF 0 (X+1) (β+1)) (.all (.all (.all (.imp (valF 3 2 0) (.imp (valF 3 1 0) (.eq 2 1))))))))

theorem injectsS (env : Nat → V) (X β : Nat) :
    sat (injectsF X β) env ↔ injects (env X) (env β) := by
  simp only [injectsF,injects,emb,maps,exS,andS,mapsS,sat,valS,push]


theorem leastRank (H : ZF V) (u : wellOrderable X) :
    ∃ κ, ord κ ∧ injects X κ ∧ ∀ i, i ∈ κ → ¬ injects X i := by
  obtain ⟨β,ob,inj⟩ := u
  obtain ⟨a,s⟩ := adjunction H β β
  obtain ⟨i,ia,m,n'⟩ := firstExists H (succOrd ob s) (injects X) (injectsF 1 0)
    (fun _ => X) (by intro; simp only [injectsS,push]) ⟨β,succMem s,inj⟩
  exact ⟨i,ordLe ob ((s i).mp ia),m,n'⟩

def signatureSet (w f s b x : V) := ∀ i, i ∈ x ↔ i ∈ w ∧ ((void i ∧ b = w) ∨
    ∃ n h y, succ n i ∧ atNode f n h y ∧ val s h y)
def player (w f g i b s : V) := strategy w s ∧ (b = w ∨ void b) ∧
  ∃ x, signatureSet w f s b x ∧ val g x i

def strategyF (w s : Nat) : F :=
  (both (.all (.imp (.mem 0 (s+1)) (ex (ex (both (historyF (w+3) 1) (both (.mem 0 (w+3)) (pairF 2 1 0))))))) (.all (.imp (historyF (w+1) 0) (ex (.all (iffF (valF (s+3) 2 0) (.eq 0 1)))))))

theorem strategyS (env : Nat → V) (w s : Nat) :
    sat (strategyF w s) env ↔ strategy (env w) (env s) := by
  simp only [strategyF,strategy,graph,el,andS,sat,exS,historyS,pairS,iffS,valS,push]

def signatureSetF (w f s b x : Nat) : F :=
  (.all (iffF (.mem 0 (x+1)) (both (.mem 0 (w+1)) (alt (both (voidF 0) (.eq (b+1) (w+1))) (ex (ex (ex (both (succF 2 3) (both (atNodeF (f+4) 2 1 0) (valF (s+4) 1 0))))))))))

theorem signatureSetS (env : Nat → V) (w f s b x : Nat) :
    sat (signatureSetF w f s b x) env ↔ signatureSet (env w) (env f) (env s) (env b) (env x) := by
  simp only [signatureSetF,signatureSet,sat,iffS,andS,orS,voidS,exS,succS,atNodeS,valS,push]

def playerF (w f g i b s : Nat) : F :=
  (both (strategyF w s) (both (alt (.eq b w) (voidF b)) (ex (both (signatureSetF (w+1) (f+1) (s+1) (b+1) 0) (valF (g+1) 0 (i+1))))))

theorem playerS (env : Nat → V) (w f g i b s : Nat) :
    sat (playerF w f g i b s) env ↔ player (env w) (env f) (env g) (env i) (env b) (env s) := by
  simp only [playerF,player,andS,strategyS,orS,sat,voidS,exS,signatureSetS,valS,push]


structure Ranked (w f B g X κ : V) : Prop where
  cat : maps f w B
  list : catalogue w f
  pow : ∀ x, x ∈ X ↔ sub x w
  rank : maps g X κ
  inj : ∀ x y i, val g x i → val g y i → x = y
  bound : ord κ
  min : ∀ i, i ∈ κ → ¬ injects X i

theorem playerIndex (H : ZF V) (m : Ranked w f B g X κ) (u : strategy w s)
    (bit : b = w ∨ void b) : ∃ i, i ∈ κ ∧ player w f g i b s := by
  obtain ⟨x,ex'⟩ := sep H w (fun i => (void i ∧ b = w) ∨
      ∃ n h y, succ n i ∧ atNode f n h y ∧ val s h y)
    (alt (both (voidF 0) (.eq 1 2))
      (ex (ex (ex (both (succF 2 3) (both (atNodeF 6 2 1 0) (valF 7 1 0)))))))
    (push b (push w (push f (fun _ => s))))
    (by intro; simp only [orS,andS,voidS,sat,exS,succS,atNodeS,valS,push])
  obtain ⟨i,v⟩ := total m.rank ((m.pow x).mpr fun j jx => ((ex' j).mp jx).1)
  exact ⟨i,(typed m.rank v).2,u,bit,x,ex',v⟩

theorem signatureRead (H : ZF V) (hw : omega w) (m : Ranked w f B g X κ)
    (sc : signatureSet w f s b x) (node' : atNode f n h y) (p : succ n i) :
    i ∈ x ↔ val s h y := by
  obtain ⟨p0,q,e0⟩ := node'
  obtain ⟨j,jw,e⟩ := hw.1.2 n (typed m.cat q).1
  have iw := succEq H e p ▸ jw
  rw [sc i]
  refine ⟨?_,fun v => ⟨iw,.inr ⟨n,h,y,p,⟨p0,q,e0⟩,v⟩⟩⟩
  rintro ⟨_,⟨vi,_⟩|⟨k,l,z,pk,u,v⟩⟩
  · exact (vi n (succMem p)).elim
  · have kn := predEq H pk p
    subst k
    obtain ⟨rfl,rfl⟩ := atNodeInj m.cat u (show atNode f n h y from ⟨p0,q,e0⟩)
    exact v

theorem playerUnique (H : ZF V) (hw : omega w) (m : Ranked w f B g X κ)
    (a' : player w f g i b s) (c' : player w f g i c r) : b = c ∧ s = r := by
  obtain ⟨gs,bit,x,p,xi⟩ := a'
  obtain ⟨gr,ct,y,q,yi⟩ := c'
  have xy := m.inj _ _ _ xi yi
  subst y
  obtain ⟨z,zw,vz⟩ := hw.1.1
  have read' {b s : V} (e : signatureSet w f s b x) : b = w ↔ z ∈ x := by
    refine ⟨fun a => (e z).mpr ⟨zw,.inl ⟨vz,a⟩⟩,fun k => ?_⟩
    rcases ((e z).mp k).2 with l|⟨n,_,_,nz,_⟩
    · exact l.2
    · exact (vz n (succMem nz)).elim
  constructor
  · rcases bit with l|l
    · exact l.trans (((read' q).mpr ((read' p).mp l)).symm)
    rcases ct with k|k
    · exact ((read' p).mpr ((read' q).mp k)).trans k.symm
    · exact emptyEq H l k
  · refine graphEq H gs gr ?_
    intro h j
    by_cases yes : history w h ∧ j ∈ w
    · obtain ⟨n,u⟩ := m.list h j yes.1 yes.2
      obtain ⟨z',v,e⟩ := u
      obtain ⟨k,_,t'⟩ := hw.1.2 n (typed m.cat v).1
      exact (signatureRead H hw m p ⟨z',v,e⟩ t').symm.trans
        (signatureRead H hw m q ⟨z',v,e⟩ t')
    · exact ⟨fun l => (yes (typed gs l)).elim,fun l => (yes (typed gr l)).elim⟩
end IU4103
