import IU4102FreeAssembly
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def Flagged (S E d z t X I b k : V) : Prop :=
  (∃ j, succ j b) ∧ ∃ x, ActiveLetter X I b k x ∧ RootFlag S E d z t b x

def flaggedF (S E d z t X I b k : Nat) : F :=
  both (ex (succF 0 (b+1))) (ex (both (activeLetterF (X+1) (I+1) (b+1) (k+1) 0)
    (rootFlagF (S+1) (E+1) (d+1) (z+1) (t+1) (b+1) 0)))

theorem flaggedS (s : Nat → V) (S E d z t X I b k : Nat) :
    sat (flaggedF S E d z t X I b k) s ↔
      Flagged (s S) (s E) (s d) (s z) (s t) (s X) (s I) (s b) (s k) := by
  simp only [flaggedF,Flagged,andS,exS,succS,activeLetterS,rootFlagS,push]

def SlotReflect (a L W E S E' d z t t' X I Y I' b i F₀ F₁ : V) : Prop :=
  ∀ k l r s x y, FreeSlot a L W i r k → FreeSlot a L W i s l → val F₀ r x → val F₁ s y →
    rel E i x y → LetterEq E' X I Y I' b k l ∧
      (Flagged S E' d z t X I b k ↔ Flagged S E' d z t' Y I' b l)

def slotReflectF (a L W E S E' d z t t' X I Y I' b i F₀ F₁ : Nat) : F :=
  .all <| .all <| .all <| .all <| .all <| .all <|
    .imp (freeSlotF (a+6) (L+6) (W+6) (i+6) 3 5) <|
    .imp (freeSlotF (a+6) (L+6) (W+6) (i+6) 2 4) <|
    .imp (valF (F₀+6) 3 1) <| .imp (valF (F₁+6) 2 0) <| .imp (relF (E+6) (i+6) 1 0) <|
    both (letterEqF (E'+6) (X+6) (I+6) (Y+6) (I'+6) (b+6) 5 4)
      (iffF (flaggedF (S+6) (E'+6) (d+6) (z+6) (t+6) (X+6) (I+6) (b+6) 5)
        (flaggedF (S+6) (E'+6) (d+6) (z+6) (t'+6) (Y+6) (I'+6) (b+6) 4))

theorem slotReflectS (s : Nat → V) (a L W E S E' d z t t' X I Y I' b i F₀ F₁ : Nat) :
    sat (slotReflectF a L W E S E' d z t t' X I Y I' b i F₀ F₁) s ↔
      SlotReflect (s a) (s L) (s W) (s E) (s S) (s E') (s d) (s z) (s t) (s t') (s X) (s I) (s Y) (s I') (s b) (s i) (s F₀) (s F₁) := by
  simp only [slotReflectF,SlotReflect,sat,freeSlotS,valS,relS,andS,letterEqS,iffS,flaggedS,push]

def SlotSupply (w a L W E E' X I Y I' b i F₀ F₁ : V) : Prop :=
  ∀ k l r x, l ∈ w → FreeSlot a L W i r k → val F₀ r x → LetterEq E' X I Y I' b k l →
    ∃ s y, FreeSlot a L W i s l ∧ val F₁ s y ∧ rel E i x y

def slotSupplyF (w a L W E E' X I Y I' b i F₀ F₁ : Nat) : F :=
  .all <| .all <| .all <| .all <| .imp (.mem 2 (w+4)) <|
    .imp (freeSlotF (a+4) (L+4) (W+4) (i+4) 1 3) <| .imp (valF (F₀+4) 1 0) <|
    .imp (letterEqF (E'+4) (X+4) (I+4) (Y+4) (I'+4) (b+4) 3 2) <|
    ex <| ex <| both (freeSlotF (a+6) (L+6) (W+6) (i+6) 1 4) <|
    both (valF (F₁+6) 1 0) (relF (E+6) (i+6) 2 0)

theorem slotSupplyS (s : Nat → V) (w a L W E E' X I Y I' b i F₀ F₁ : Nat) :
    sat (slotSupplyF w a L W E E' X I Y I' b i F₀ F₁) s ↔
      SlotSupply (s w) (s a) (s L) (s W) (s E) (s E') (s X) (s I) (s Y) (s I') (s b) (s i) (s F₀) (s F₁) := by
  simp only [slotSupplyF,SlotSupply,sat,freeSlotS,valS,letterEqS,exS,andS,relS,push]

def LetterLink (w a L W E S E' d z t t' X I Y I' b i F₀ F₁ : V) : Prop :=
  SlotReflect a L W E S E' d z t t' X I Y I' b i F₀ F₁ ∧
    (rel E' d t t' → SlotSupply w a L W E E' X I Y I' b i F₀ F₁)

def letterLinkF (w a L W E S E' d z t t' X I Y I' b i F₀ F₁ : Nat) : F :=
  both (slotReflectF a L W E S E' d z t t' X I Y I' b i F₀ F₁) <|
    .imp (relF E' d t t') (slotSupplyF w a L W E E' X I Y I' b i F₀ F₁)

theorem letterLinkS (s : Nat → V) (w a L W E S E' d z t t' X I Y I' b i F₀ F₁ : Nat) :
    sat (letterLinkF w a L W E S E' d z t t' X I Y I' b i F₀ F₁) s ↔
      LetterLink (s w) (s a) (s L) (s W) (s E) (s S) (s E') (s d) (s z) (s t) (s t') (s X) (s I) (s Y) (s I') (s b) (s i) (s F₀) (s F₁) := by
  simp only [letterLinkF,LetterLink,andS,slotReflectS,sat,relS,slotSupplyS]

theorem LetterEq.swap {E X I Y J b k l C : V}
    (eq : LetterEq E X I Y J b k l) (eqv : EquivAt C E b) :
    LetterEq E Y J X I b l k := by
  rcases eq with ⟨a,b⟩|⟨x,y,xk,yl,e⟩
  · exact .inl ⟨b,a⟩
  · exact .inr ⟨y,x,yl,xk,eqv.2.1 x y e⟩

theorem LetterLink.surject {w a L W E S E' d z t t' X I Y I' b i F₀ F₁ : V} {C : V}
    (link : LetterLink w a L W E S E' d z t t' X I Y I' b i F₀ F₁) (hw : omega w) (lad : ladder w a L)
    (sp : SpacedLadders w a L) (wd : PhysicalWordBijections w a L W)
    (gf : RankedRoster w C i F₀) (sim : LayerSimulation E' X Y)
    (gi : graph I' (el Y) (el w)) (top : rel E' d t t') : hit E i F₀ F₁ := by
  intro r x rx
  obtain ⟨k,rk⟩ := freeSlotTotal (i := i) hw lad sp wd (typed gf rx).1
  have get : ∃ l, l ∈ w ∧ LetterEq E' X I Y I' b k l := by
    by_cases used : ∃ v, ActiveLetter X I b k v
    · obtain ⟨v,n,s,p,px,pv,pn⟩ := used
      obtain ⟨q,qy,c,v',y,pv',qy',e⟩ := sim p px
      obtain ⟨ec,ev⟩ := pairInj pv' pv
      subst c; subst v'
      obtain ⟨m,qm⟩ := total gi qy
      obtain ⟨l,lw,ml⟩ := hw.1.2 m (typed gi qm).2
      exact ⟨l,lw,.inr ⟨v,y,⟨n,s,p,px,pv,pn⟩,⟨m,ml,q,qy,qy',qm⟩,e⟩⟩
    · obtain ⟨j,jw,zj⟩ := hw.1.1
      exact ⟨j,jw,.inl ⟨used,blankZero zj⟩⟩
  obtain ⟨l,lw,eq⟩ := get
  obtain ⟨s,y,_,sy,xy⟩ := link.2 top k l r x lw rk rx eq
  exact ⟨s,y,sy,xy⟩


end IU4102.Native
