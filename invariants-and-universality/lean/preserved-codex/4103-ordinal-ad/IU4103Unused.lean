import IU4103Ranks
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

def usedDuel (w t b d z o s h x i : V) := ∃ r, val h i r ∧ duel w t b d z o s x r
def unused (h r : V) := ¬ ∃ j, val h j r
def spare (w t b d z o s h g k : V) :=
  ∃ x r, val g x k ∧ duel w t b d z o s x r ∧ unused h r
def firstSpare (w t b d z o s h g κ k : V) := firstOn κ (spare w t b d z o s h g) k
def selectDuel (w t b d z o s h g κ r : V) := unused h r ∧
  ∃ k x, firstSpare w t b d z o s h g κ k ∧ val g x k ∧ duel w t b d z o s x r

def usedDuelF (w t b d z o s h x i : Nat) : F :=
  (ex (both (valF (h+1) (i+1) 0) (duelF (w+1) (t+1) (b+1) (d+1) (z+1) (o+1) (s+1) (x+1) 0)))

theorem usedDuelS (env : Nat → V) (w t b d z o s h x i : Nat) :
    sat (usedDuelF w t b d z o s h x i) env ↔ usedDuel (env w) (env t) (env b) (env d) (env z) (env o) (env s) (env h) (env x) (env i) := by
  simp only [usedDuelF,usedDuel,exS,andS,valS,duelS,push]

def unusedF (h r : Nat) : F :=
  (.imp (ex (valF (h+1) 0 (r+1))) (.bot))

theorem unusedS (env : Nat → V) (h r : Nat) :
    sat (unusedF h r) env ↔ unused (env h) (env r) := by
  simp only [unusedF,unused,Not,sat,exS,valS,push]

def spareF (w t b d z o s h g k : Nat) : F :=
  (ex (ex (both (valF (g+2) 1 (k+2)) (both (duelF (w+2) (t+2) (b+2) (d+2) (z+2) (o+2) (s+2) 1 0) (unusedF (h+2) 0)))))

theorem spareS (env : Nat → V) (w t b d z o s h g k : Nat) :
    sat (spareF w t b d z o s h g k) env ↔ spare (env w) (env t) (env b) (env d) (env z) (env o) (env s) (env h) (env g) (env k) := by
  simp only [spareF,spare,exS,andS,valS,duelS,unusedS,push]

def firstSpareF (w t b d z o s h g κ k : Nat) : F :=
  (both (.mem k κ) (both (spareF w t b d z o s h g k) (.all (.imp (.mem 0 (k+1)) (.imp (spareF (w+1) (t+1) (b+1) (d+1) (z+1) (o+1) (s+1) (h+1) (g+1) 0) (.bot))))))

theorem firstSpareS (env : Nat → V) (w t b d z o s h g κ k : Nat) :
    sat (firstSpareF w t b d z o s h g κ k) env ↔ firstSpare (env w) (env t) (env b) (env d) (env z) (env o) (env s) (env h) (env g) (env κ) (env k) := by
  simp only [firstSpareF,firstSpare,firstOn,Not,andS,sat,spareS,push]

def selectDuelF (w t b d z o s h g κ r : Nat) : F :=
  (both (unusedF h r) (ex (ex (both (firstSpareF (w+2) (t+2) (b+2) (d+2) (z+2) (o+2) (s+2) (h+2) (g+2) (κ+2) 1) (both (valF (g+2) 0 1) (duelF (w+2) (t+2) (b+2) (d+2) (z+2) (o+2) (s+2) 0 (r+2)))))))

theorem selectDuelS (env : Nat → V) (w t b d z o s h g κ r : Nat) :
    sat (selectDuelF w t b d z o s h g κ r) env ↔ selectDuel (env w) (env t) (env b) (env d) (env z) (env o) (env s) (env h) (env g) (env κ) (env r) := by
  simp only [selectDuelF,selectDuel,andS,unusedS,exS,firstSpareS,valS,duelS,push]


theorem spareExists (H : ZF V) (a' : Board w t d z o) (m : Ranked w f B g X κ)
    (ik : i ∈ κ) (h' : maps h i R) (u : strategy w s) (b : V) :
    ∃ k, k ∈ κ ∧ spare w t b d z o s h g k := by
  apply Classical.byContradiction
  intro no
  apply m.min i ik
  refine injectIndex H (ordMember m.bound ik) (usedDuel w t b d z o s h)
    (usedDuelF 2 3 4 5 6 7 8 9 1 0) (push w (push t (push b (push d (push z (push o (push s (fun _ => h))))))))
    (by intros; simp only [usedDuelS,push]) ?_ ?_
  · intro x hx
    obtain ⟨k,v⟩ := total m.rank hx
    obtain ⟨r,l⟩ := duelExists H a' u b x
    have ex' : ∃ j, val h j r :=
      Classical.byContradiction fun n => no ⟨k,(typed m.rank v).2,x,r,v,l,n⟩
    obtain ⟨j,q⟩ := ex'
    exact ⟨j,(typed h' q).1,r,q,l⟩
  · rintro x y j hx hy _ ⟨r,p,l⟩ ⟨q,v,n⟩
    have e := unique h' v p
    subst q
    exact duelInj H a' ((m.pow x).mp hx) ((m.pow y).mp hy) l n

theorem selectExists (H : ZF V) (a' : Board w t d z o) (m : Ranked w f B g X κ)
    (ik : i ∈ κ) (h' : maps h i R) (u : strategy w s) (b : V) :
    ∃ r, selectDuel w t b d z o s h g κ r ∧ maps r w w := by
  obtain ⟨k,p⟩ := firstExists H m.bound (spare w t b d z o s h g)
    (spareF 1 2 3 4 5 6 7 8 9 0) (push w (push t (push b (push d (push z (push o (push s (push h (fun _ => g)))))))))
    (by intro; simp only [spareS,push]) (spareExists H a' m ik h' u b)
  obtain ⟨x,r,v,l,n⟩ := p.2.1
  exact ⟨r,⟨n,k,x,p,v,l⟩,l.1⟩

theorem selectUnique (H : ZF V) (a' : Board w t d z o) (m : Ranked w f B g X κ)
    (u : strategy w s) (l : selectDuel w t b d z o s h g κ r)
    (v : selectDuel w t b d z o s h g κ q) : r = q := by
  obtain ⟨_,k,x,k',vx,r'⟩ := l
  obtain ⟨_,j,y,j',vy,q'⟩ := v
  have eq := firstUnique H m.bound k' j'
  subst j
  have e := m.inj _ _ _ vx vy
  subst y
  exact runEq H (omegaOrd H a'.nat) (replyFn a' u b x) r' q'
end IU4103
