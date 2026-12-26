import IU4103First
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}
variable {A X Y O P I : V}

def owned (w t b i : V) := (i ∈ t ↔ b = w)
def slot (w b d n i : V) := ∃ k, val d n k ∧ ((b = w ∧ succ k i) ∨ (b ≠ w ∧ k = i))
def marked (w b d x i : V) := ∃ n, slot w b d n i ∧ n ∈ x
def reply (w t b d z o s x i h y : V) :=
  (owned w t b i ∧ val s h y) ∨
  (¬ owned w t b i) ∧ ((marked w b d x i ∧ y = o) ∨ (¬ marked w b d x i ∧ y = z))
def duel (w t b d z o s x r : V) := follows (reply w t b d z o s x) w r

def ownedF (w t b i : Nat) : F :=
  (iffF (.mem i t) (.eq b w))

theorem ownedS (env : Nat → V) (w t b i : Nat) :
    sat (ownedF w t b i) env ↔ owned (env w) (env t) (env b) (env i) := by
  simp only [ownedF,owned,iffS,sat]

def slotF (w b d n i : Nat) : F :=
  (ex (both (valF (d+1) (n+1) 0) (alt (both (.eq (b+1) (w+1)) (succF 0 (i+1))) (both (.imp (.eq (b+1) (w+1)) (.bot)) (.eq 0 (i+1))))))

theorem slotS (env : Nat → V) (w b d n i : Nat) :
    sat (slotF w b d n i) env ↔ slot (env w) (env b) (env d) (env n) (env i) := by
  simp only [slotF,slot,Ne,Not,exS,andS,valS,orS,sat,succS,push]

def markedF (w b d x i : Nat) : F :=
  (ex (both (slotF (w+1) (b+1) (d+1) 0 (i+1)) (.mem 0 (x+1))))

theorem markedS (env : Nat → V) (w b d x i : Nat) :
    sat (markedF w b d x i) env ↔ marked (env w) (env b) (env d) (env x) (env i) := by
  simp only [markedF,marked,exS,andS,slotS,sat,push]

def replyF (w t b d z o s x i h y : Nat) : F :=
  (alt (both (ownedF w t b i) (valF s h y)) (both (.imp (ownedF w t b i) (.bot)) (alt (both (markedF w b d x i) (.eq y o)) (both (.imp (markedF w b d x i) (.bot)) (.eq y z)))))

theorem replyS (env : Nat → V) (w t b d z o s x i h y : Nat) :
    sat (replyF w t b d z o s x i h y) env ↔ reply (env w) (env t) (env b) (env d) (env z) (env o) (env s) (env x) (env i) (env h) (env y) := by
  simp only [replyF,reply,Not,orS,andS,ownedS,valS,sat,markedS]

def duelF (w t b d z o s x r : Nat) : F :=
  (both (mapsF r w w) (.all (.imp (.mem 0 (w+1)) (.all (.imp (pastF (r+2) 1 0) (.all (.imp (valF (r+3) 2 0) (replyF (w+3) (t+3) (b+3) (d+3) (z+3) (o+3) (s+3) (x+3) 2 1 0))))))))

theorem duelS (env : Nat → V) (w t b d z o s x r : Nat) :
    sat (duelF w t b d z o s x r) env ↔ duel (env w) (env t) (env b) (env d) (env z) (env o) (env s) (env x) (env r) := by
  simp only [duelF,duel,follows,andS,mapsS,sat,pastS,valS,replyS,push]


structure Board (w t d z o : V) : Prop where
  nat : omega w
  turn : turns w t
  twice : EvenMap w t d
  zero : z ∈ w
  one : o ∈ w
  nil : void z
  diff : z ≠ o

variable {o : V}
theorem getSlot (a' : Board w t d z o) (nw : n ∈ w) (b : V) :
    ∃ i, i ∈ w ∧ ¬ owned w t b i ∧ slot w b d n i := by
  obtain ⟨k,v⟩ := total a'.twice.map nw
  have kw := (typed a'.twice.map v).2
  have kt := a'.twice.even n k v
  by_cases e : b = w
  · obtain ⟨i,iw,s⟩ := a'.nat.1.2 k kw
    exact ⟨i,iw,fun h => ((a'.turn.2 k kw).2 i s).mp (h.mpr e) kt,k,v,.inl ⟨e,s⟩⟩
  · exact ⟨k,kw,fun h => e (h.mp kt),k,v,.inr ⟨e,rfl⟩⟩

theorem slotInj (H : ZF V) (a' : Board w t d z o) (u : slot w b d n i)
    (v : slot w b d m i) : n = m := by
  obtain ⟨k,l,x⟩ := u
  obtain ⟨j,r,y⟩ := v
  have e : k = j := by
    rcases x with ⟨e,s⟩|⟨ne,s⟩ <;> rcases y with ⟨f,p⟩|⟨nf,p⟩
    · exact predEq H s p
    · exact (nf e).elim
    · exact (ne f).elim
    · exact s.trans p.symm
  exact a'.twice.inj n m j (e ▸ l) r

theorem replyFn (a' : Board w t d z o) (g : strategy w s) (b x : V) :
    stepFn (reply w t b d z o s x) w w := by
  intro i iw h gh
  by_cases mine : owned w t b i
  · obtain ⟨y,v⟩ := total g (show history w h from ⟨i,iw,gh⟩)
    exact ⟨y,(typed g v).2,fun _ _ => ⟨fun l => l.elim (fun a => unique g a.2 v)
      (fun a => (a.1 mine).elim),fun e => .inl ⟨mine,e.symm ▸ v⟩⟩⟩
  by_cases bit : marked w b d x i
  · exact ⟨o,a'.one,fun _ _ => ⟨fun l => l.elim (fun u => (mine u.1).elim)
      (fun u => u.2.elim And.right (fun j => (j.1 bit).elim)),
      fun e => .inr ⟨mine,.inl ⟨bit,e⟩⟩⟩⟩
  · exact ⟨z,a'.zero,fun _ _ => ⟨fun l => l.elim (fun u => (mine u.1).elim)
      (fun u => u.2.elim (fun j => (bit j.1).elim) And.right),
      fun e => .inr ⟨mine,.inr ⟨bit,e⟩⟩⟩⟩

theorem duelExists (H : ZF V) (a' : Board w t d z o) (g : strategy w s) (b x : V) :
    ∃ r, duel w t b d z o s x r :=
  play H (omegaOrd H a'.nat) _ (replyF 3 4 5 6 7 8 9 10 2 1 0)
    (push w (push t (push b (push d (push z (push o (push s (fun _ => x))))))))
    (by intros; simp only [replyS,push]) (replyFn a' g b x)

theorem duelObeys (H : ZF V) (g : strategy w s) (l : duel w t b d z o s x r) :
    obey w t s r (b = w) := by
  intro i iw mine h gh sh y vy
  obtain ⟨v,k⟩ := total l.1 iw
  rcases l.2 _ iw _ (pastEq H l.1 gh sh) _ k with ⟨_,a'⟩|⟨n,_⟩
  · exact unique g a' vy ▸ k
  · exact (n mine).elim

theorem duelDecode (H : ZF V) (a' : Board w t d z o) (l : duel w t b d z o s x r)
    (iw : i ∈ w) (m' : ¬ owned w t b i) (u : slot w b d n i) : n ∈ x ↔ val r i o := by
  obtain ⟨h,hp⟩ := pastExists H r i
  obtain ⟨v,k⟩ := total l.1 iw
  rcases l.2 i iw h hp _ k with ⟨m,_⟩|⟨_,⟨⟨j,p,jx⟩,e⟩|⟨no,e⟩⟩
  · exact (m' m).elim
  · exact iff_of_true ((slotInj H a' p u) ▸ jx) (e ▸ k)
  · exact ⟨fun nx => (no ⟨n,u,nx⟩).elim,fun io =>
      (a'.diff (e.symm.trans (unique l.1 k io))).elim⟩

theorem duelInj (H : ZF V) (a' : Board w t d z o) (xw : sub x w) (yw : sub y w)
    (l : duel w t b d z o s x r) (q : duel w t b d z o s y r) : x = y := by
  have eq (i : V) (iw : i ∈ w) : i ∈ x ↔ i ∈ y := by
    obtain ⟨j,jw,u,v⟩ := getSlot a' iw b
    exact (duelDecode H a' l jw u v).trans (duelDecode H a' q jw u v).symm
  exact ext H fun i => ⟨fun h => (eq i (xw i h)).mp h,fun h => (eq i (yw i h)).mpr h⟩
end IU4103
