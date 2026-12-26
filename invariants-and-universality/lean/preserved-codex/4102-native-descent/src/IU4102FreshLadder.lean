import IU4102SpacedAvoidance
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def MapBound (t R n b : V) : Prop :=
  b ∈ t ∧ ∀ k y, k ∈ n → val R k y → le y b

def mapBoundF (t R n b : Nat) : F :=
  both (.mem b t) <| .all <| .all <| .imp (.mem 1 (n+2)) <| .imp (valF (R+2) 1 0)
    (alt (.mem 0 (b+2)) (.eq 0 (b+2)))

theorem mapBoundS (s : Nat → V) (t R n b : Nat) :
    sat (mapBoundF t R n b) s ↔ MapBound (s t) (s R) (s n) (s b) := by
  simp only [mapBoundF,MapBound,andS,sat,valS,orS,push,le]

theorem finiteMapBound (H : ZF V) {w t R n base : V} (hw : omega w) (ot : ord t)
    (bt : base ∈ t) (nw : n ∈ w) (hR : maps R n t) : ∃ b, MapBound t R n b := by
  have on := ordMember (omegaOrd H hw) nw
  have pp : ∀ k, k ∈ w → le k n → ∃ b, MapBound t R k b := by
    refine stepInduction H hw (fun k => le k n → ∃ b, MapBound t R k b)
      (.imp (alt (.mem 0 1) (.eq 0 1)) (ex (mapBoundF 3 4 1 0))) (push n (push t fun _ => R))
      (by intros; simp only [le,sat,orS,exS,mapBoundS,push])
      (fun _ _ v _ => ⟨base,bt,fun m _ mk => (v m mk).elim⟩) ?_
    intro k k' _ _ s prev k'n
    have kn := subOfLe on k'n k ((s k).mpr (.inr rfl))
    obtain ⟨b,hb⟩ := prev (.inl kn)
    obtain ⟨x,kx⟩ := total hR kn
    obtain ⟨c,ct,bc,xc⟩ : ∃ c, c ∈ t ∧ le b c ∧ le x c := by
      rcases comparable H ot hb.1 (typed hR kx).2 with h|h
      · exact ⟨x,(typed hR kx).2,h,.inr rfl⟩
      · exact ⟨b,hb.1,.inr rfl,.inl h⟩
    refine ⟨c,ct,?_⟩
    intro m y mk my
    rcases (s m).mp mk with h|h
    · exact leTrans (ordMember ot ct) (hb.2 m y h my) bc
    · subst m
      exact (unique hR my kx).symm ▸ xc
  exact pp n nw (.inr rfl)

def FreshAbove (S b q n R y : V) : Prop :=
  y ∈ S ∧ b ∈ y ∧ (∀ x, val q n x → x ∈ y) ∧ ∀ k x, val R k x → x ∈ y

def freshAboveF (S b q n R y : Nat) : F :=
  both (.mem y S) <| both (.mem b y) <|
    both (.all (.imp (valF (q+1) (n+1) 0) (.mem 0 (y+1))))
      (.all (.all (.imp (valF (R+2) 1 0) (.mem 0 (y+2)))))

theorem freshAboveS (s : Nat → V) (S b q n R y : Nat) :
    sat (freshAboveF S b q n R y) s ↔ FreshAbove (s S) (s b) (s q) (s n) (s R) (s y) := by
  simp only [freshAboveF,FreshAbove,andS,sat,valS,push]

def ChosenFresh (w t S b q n R y : V) : Prop :=
  (n ∈ w ∧ firstOn t (FreshAbove S b q n R) y) ∨ (n ∉ w ∧ y = b)

def chosenFreshF (w t S b q n R y : Nat) : F :=
  alt (both (.mem n w) (both (.mem y t) (both (freshAboveF S b q n R y)
    (.all (.imp (.mem 0 (y+1)) (.imp (freshAboveF (S+1) (b+1) (q+1) (n+1) (R+1) 0) .bot))))))
    (both (.imp (.mem n w) .bot) (.eq y b))

theorem chosenFreshS (s : Nat → V) (w t S b q n R y : Nat) :
    sat (chosenFreshF w t S b q n R y) s ↔
      ChosenFresh (s w) (s t) (s S) (s b) (s q) (s n) (s R) (s y) := by
  simp only [chosenFreshF,ChosenFresh,firstOn,andS,orS,sat,freshAboveS,push,Not]

def freshProgram : F := chosenFreshF 3 4 5 6 7 1 2 0
def freshEnvironment (w t S b q : V) : Nat → V :=
  push w (push t (push S (push b fun _ => q)))

theorem freshProgramS (w t S b q n R y : V) :
    FuncStep freshProgram (freshEnvironment w t S b q) n R y ↔ ChosenFresh w t S b q n R y := by
  simp only [freshProgram,freshEnvironment,FuncStep,chosenFreshS,push]

theorem freshLadderTotal (H : ZF V) {w t S b q : V} (hw : omega w) (ot : ord t)
    (bt : b ∈ t) (unbounded : ∀ x, x ∈ t → ∃ y, y ∈ t ∧ y ∈ S ∧ x ∈ y)
    (hq : maps q w t) :
    RecTotal freshProgram (freshEnvironment w t S b q) w := by
  intro n R nw hR
  have en : ∃ y, ∀ z, ChosenFresh w t S b q n R z ↔ z = y := by
    rcases nw with nw|nw
    · have h' : maps R n t := retype hR.1 (by
        intro k y ky
        have kw := (omegaOrd H hw).1 n nw k (typed hR.1 ky).1
        obtain ⟨P,_,e⟩ := hR.2 k y (typed hR.1 ky).1 ky
        rcases (freshProgramS w t S b q k P y).mp e with ⟨_,s⟩|⟨no,_⟩
        · exact s.1
        · exact (no kw).elim)
      obtain ⟨c,hc⟩ := finiteMapBound H hw ot bt nw h'
      obtain ⟨u,nu⟩ := total hq nw
      have upper (l r : V) (lt : l ∈ t) (rt : r ∈ t) : ∃ v, v ∈ t ∧ le l v ∧ le r v := by
        rcases comparable H ot lt rt with e|e
        · exact ⟨r,rt,e,.inr rfl⟩
        · exact ⟨l,lt,.inr rfl,.inl e⟩
      obtain ⟨d,dt,bd,cd⟩ := upper b c bt hc.1
      obtain ⟨e,et,de,ue⟩ := upper d u dt (typed hq nu).2
      obtain ⟨y,yt,yS,ey⟩ := unbounded e et
      have hy : FreshAbove S b q n R y := by
        refine ⟨yS,(leTrans (ordMember ot et) bd de).elim
          (fun h => (ordMember ot yt).1 e ey b h) (fun h => h.symm ▸ ey),?_,?_⟩
        · intro x nx
          rw [unique hq nx nu]
          exact ue.elim (fun h => (ordMember ot yt).1 e ey u h) (fun h => h.symm ▸ ey)
        · intro k x kx
          have xx := leTrans (ordMember ot et) (leTrans (ordMember ot dt) (hc.2 k x (typed h' kx).1 kx) cd) de
          exact xx.elim (fun h => (ordMember ot yt).1 e ey x h) (fun h => h.symm ▸ ey)
      obtain ⟨v,ev⟩ := firstExists H ot (FreshAbove S b q n R)
        (freshAboveF 1 2 3 4 5 0) (push S (push b (push q (push n fun _ => R))))
        (by intro; simp only [freshAboveS,push]) ⟨y,yt,hy⟩
      exact ⟨v,fun z => ⟨fun h => h.elim (fun h' => firstUnique H ot h'.2 ev)
        (fun h' => (h'.1 nw).elim),fun h => .inl ⟨nw,h.symm ▸ ev⟩⟩⟩
    · subst n
      have nr := noSelfMem H w
      exact ⟨b,fun z => ⟨fun h => h.elim (fun e => (nr e.1).elim) And.right,
        fun e => .inr ⟨nr,e⟩⟩⟩
  obtain ⟨y,ey⟩ := en
  exact ⟨y,fun z => (freshProgramS w t S b q n R z).trans (ey z)⟩

end IU4102.Native
