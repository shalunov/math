import IU4102JointSpace
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}

def HasParent (w a L W i k : V) : Prop :=
  ∃ r m, PhysicalParent w a L W i k r m

def hasParentF (w a L W i k : Nat) : F :=
  ex (ex (physicalParentF (w+2) (a+2) (L+2) (W+2) (i+2) (k+2) 1 0))

theorem hasParentS (s : Nat → V) (w a L W i k : Nat) :
    sat (hasParentF w a L W i k) s ↔
      HasParent (s w) (s a) (s L) (s W) (s i) (s k) := by
  simp only [hasParentF,HasParent,exS,physicalParentS,push]

def ParentMove (w a L W i S k l : V) : Prop :=
  ((¬ HasParent w a L W i k) ∧ (¬ HasParent w a L W i l)) ∨
    ∃ r m n, PhysicalParent w a L W i k r m ∧ PhysicalParent w a L W i l r n ∧ rel S r m n

def parentMoveF (w a L W i S k l : Nat) : F :=
  alt (both (.imp (hasParentF w a L W i k) .bot) (.imp (hasParentF w a L W i l) .bot))
    (ex (ex (ex (both (physicalParentF (w+3) (a+3) (L+3) (W+3) (i+3) (k+3) 2 1)
      (both (physicalParentF (w+3) (a+3) (L+3) (W+3) (i+3) (l+3) 2 0) (relF (S+3) 2 1 0))))))

theorem parentMoveS (s : Nat → V) (w a L W i S k l : Nat) :
    sat (parentMoveF w a L W i S k l) s ↔
      ParentMove (s w) (s a) (s L) (s W) (s i) (s S) (s k) (s l) := by
  simp only [parentMoveF,ParentMove,orS,andS,sat,Not,hasParentS,exS,physicalParentS,relS,push]

def NextSlot (w a L W i S k l : V) : Prop :=
  l ∈ w ∧ ParentMove w a L W i S k l ∧ ∃ d, FreeSlot a L W i k d ∧ FreeSlot a L W i l d

def nextSlotF (w a L W i S k l : Nat) : F :=
  both (.mem l w) (both (parentMoveF w a L W i S k l)
    (ex (both (freeSlotF (a+1) (L+1) (W+1) (i+1) (k+1) 0)
      (freeSlotF (a+1) (L+1) (W+1) (i+1) (l+1) 0))))

theorem nextSlotS (s : Nat → V) (w a L W i S k l : Nat) :
    sat (nextSlotF w a L W i S k l) s ↔
      NextSlot (s w) (s a) (s L) (s W) (s i) (s S) (s k) (s l) := by
  simp only [nextSlotF,NextSlot,sat,andS,parentMoveS,exS,freeSlotS,push]

variable (trees : AddressTrees w a L W)
include trees

theorem AddressTrees.parentType (km : PhysicalParent w a L W i k r m) :
    r ∈ i ∧ m ∈ w ∧ ∃ n j, ParentStem w a L i r n j := by
  obtain ⟨n,j,_,_,_,g,⟨l,la,nw,jw,jn,ni,jr⟩,_,_,_,rg,tm⟩ := km
  exact ⟨ladderStrict trees.ladders ni jr (succMem jn),(typed (trees.decode la jr jn rg).1 tm).2,
    n,j,l,la,nw,jw,jn,ni,jr⟩

theorem AddressTrees.nextSlot (H : ZF V) (bank : SlotBank w i S) (kw : k ∈ w) :
    ∃ l, NextSlot w a L W i S k l := by
  obtain ⟨d,dw,kd⟩ := trees.digit (i := i) kw
  by_cases p : HasParent w a L W i k
  · obtain ⟨r,m,km⟩ := p
    obtain ⟨ri,mw,_,_,stem⟩ := trees.parentType km
    obtain ⟨n,mn⟩ := bank.defined ri mw
    obtain ⟨l,lw,ln,ld⟩ := trees.child H stem (bank.types mn).2.2 dw
    exact ⟨l,lw,.inr ⟨r,m,n,km,ln,mn⟩,d,kd,ld⟩
  exact ⟨k,kw,.inl ⟨p,p⟩,d,kd,kd⟩

theorem AddressTrees.prevSlot (H : ZF V) (bank : SlotBank w i S) (lw : l ∈ w) :
    ∃ k, k ∈ w ∧ NextSlot w a L W i S k l := by
  obtain ⟨d,dw,ld⟩ := trees.digit (i := i) lw
  by_cases p : HasParent w a L W i l
  · obtain ⟨r,n,ln⟩ := p
    obtain ⟨ri,nw,_,_,stem⟩ := trees.parentType ln
    obtain ⟨m,mn⟩ := bank.ontoAt ri nw
    obtain ⟨k,kw,km,kd⟩ := trees.child H stem (bank.types mn).2.1 dw
    exact ⟨k,kw,lw,.inr ⟨r,m,n,km,ln,mn⟩,d,kd,ld⟩
  exact ⟨l,lw,lw,.inl ⟨p,p⟩,d,ld,ld⟩

theorem AddressTrees.parentMoveLaw (H : ZF V) (bank : SlotBank w i S)
    (h' : ParentMove w a L W i S k l) (mn : rel S r m n) :
    PhysicalParent w a L W i k r m ↔ PhysicalParent w a L W i l r n := by
  rcases h' with ⟨no,no'⟩|⟨s,b,c,kb,lc,bc⟩
  · exact iff_of_false (fun km => no ⟨r,m,km⟩) (fun ln => no' ⟨r,n,ln⟩)
  constructor
  · intro km
    obtain ⟨e,e'⟩ := physicalParentUnique H trees.nats trees.ladders trees.spaced trees.words kb km
    subst s; subst b
    exact (bank.single bc mn) ▸ lc
  · intro ln
    obtain ⟨e,e'⟩ := physicalParentUnique H trees.nats trees.ladders trees.spaced trees.words lc ln
    subst s; subst c
    exact (bank.distinct bc mn) ▸ kb


end IU4102.Native
