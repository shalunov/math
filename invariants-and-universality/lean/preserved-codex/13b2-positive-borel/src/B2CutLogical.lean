import B2CutAtoms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {s₀ : SharpTruthFrame V X B} {g₀ : V.obj} {a₀ b₀ i₀ t₀ j₀ : Nat}

theorem cutProgram.implication (p : cutProgram V P e k) (s : markedFrame V s₀)
    (g : V.mem g₀ s₀.E) (i : Nat) :
    (∃ a b, V.atPair s₀.L (V.ordered (sharpProgramCode V e k i) g₀) a ∧
      V.atPair s₀.R (V.ordered (sharpProgramCode V e k i) g₀) b ∧
      (V.mem a s₀.S → V.mem b s₀.S)) ↔
    ∃ l r, (5,i,l) ∈ cutSlots ∧ (6,i,r) ∈ cutSlots ∧
      (readsMark V e k s₀.S g₀ l → readsMark V e k s₀.S g₀ r) := by
  obtain ⟨_,_,_,_,_,_,_,fl,fr,_⟩ := p.valid s
  have n (j : Nat) := (s₀.nodes _).mpr ⟨_,_,p.code s j,g,rfl⟩
  constructor
  · rintro ⟨a,b,l,r,q⟩
    obtain ⟨x,y,z,v,rfl,f⟩ := (s₀.left.2 _ _ (n i) (sharp_rel_bound_cross s₀.left l).2).mp l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v
    obtain ⟨x',y',z',v',rfl,f'⟩ := (s₀.right.2 _ _ (n i) (sharp_rel_bound_cross s₀.right r).2).mp r
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v'
    obtain ⟨j,t,rfl⟩ := (p.child s i 5 fl _).mp f
    obtain ⟨j',t',rfl⟩ := (p.child s i 6 fr _).mp f'
    exact ⟨j,j',t,t',q⟩
  rintro ⟨l,r,a,b,c⟩
  exact ⟨_,_,(s₀.left.2 _ _ (n i) (n l)).mpr
    ⟨_,_,_,rfl,rfl,(p.child s i 5 fl _).mpr ⟨l,a,rfl⟩⟩,
    (s₀.right.2 _ _ (n i) (n r)).mpr
    ⟨_,_,_,rfl,rfl,(p.child s i 6 fr _).mpr ⟨r,b,rfl⟩⟩,c⟩

theorem cutProgram.quantifier (p : cutProgram V P e k) (s : markedFrame V s₀)
    (g : V.mem g₀ s₀.E) (i : Nat) :
    (V.mem (V.ordered (sharpProgramCode V e k i) g₀) s₀.Q ∧
      ∀ a, V.atPair s₀.H (V.ordered (sharpProgramCode V e k i) g₀) a → V.mem a s₀.S) ↔
    ∃ j, (7,i,j) ∈ cutSlots ∧ ∀ x b, V.mem x X → V.mem b s₀.E →
      sharpAssignmentPush V g₀ b x → readsMark V e k s₀.S b j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q⟩ := p.valid s
  have n := (s₀.nodes _).mpr ⟨_,_,p.code s i,g,rfl⟩
  constructor
  · rintro ⟨h,a⟩
    obtain ⟨_,x,y,z,v,t⟩ := (s₀.quant _).mp h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v
    obtain ⟨j,r,rfl⟩ := (p.child s i 7 q _).mp t
    refine ⟨j,r,?_⟩
    intro x b m u d
    exact a _ ((s₀.body _ _ n ((s₀.nodes _).mpr ⟨_,_,p.code s j,u,rfl⟩)).mpr
      ⟨_,_,_,_,_,rfl,rfl,t,m,d⟩)
  rintro ⟨j,r,h⟩
  refine ⟨(s₀.quant _).mpr ⟨n,_,_,_,rfl,(p.child s i 7 q _).mpr ⟨j,r,rfl⟩⟩,?_⟩
  intro a l
  have d := (s₀.children _ _ n (.inr (.inr l))).1
  obtain ⟨c,z,b,u,x,v,rfl,w,y,t⟩ := (s₀.body _ _ n d).mp l
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v
  obtain ⟨j',r',rfl⟩ := (p.child s i 7 q _).mp w
  obtain rfl := cutSlot_function r r'
  obtain ⟨_,_,_,m,q⟩ := (s₀.nodes _).mp d
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) q
  exact h _ _ y m t


end IU13B2.Dyadic.InternalTree.Loom
