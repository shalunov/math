import RelayFactors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def coupled (V : ZFCModel.{0}) (P Q z : V.obj) :=
  ∃ a, V.mem a P ∧ ∃ x, V.mem x Q ∧ z = V.ordered a x ∧ Covered V a x

theorem ciCoupled (P Q z : Nat) :
    codesIn (fun V _ r => coupled V (r P) (r Q) (r z)) :=
  (ciBex P (ciBex (Q+1) (ciAnd (ciOrdered (z+2) 1 0) (ciCovered 1 0))))

def coupling (V : ZFCModel.{0}) (o c z r : V.obj) :=
  ∃ a x b y s J t K, z = V.ordered a x ∧ r = V.ordered b y ∧
    x = V.ordered s J ∧ y = V.ordered t K ∧ V.sub b a ∧ Compare V o c a s J t K

theorem ciCoupling (o c z r : Nat) : codesIn (fun V _ d =>
    coupling V (d o) (d c) (d z) (d r)) := by
  apply ciChange (ciSome (ciSome (ciSome (ciSome (ciSome (ciSome (ciSome (ciSome (ciAnd (ciOrdered (z+8) 7 6)
      (ciAnd (ciOrdered (r+8) 5 4) (ciAnd (ciOrdered 6 3 2) (ciAnd (ciOrdered 4 1 0) (ciAnd (ciSub 5
      7) (ciCompare (o+8) (c+8) 7 3 2 1 0))))))))))))))
  intro V H h d k
  constructor
  · exact fun ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,l⟩ => ⟨_,_,_,_,_,_,_,_,l⟩
  rintro ⟨_,_,_,_,_,_,_,_,i,j,m,n,l⟩
  obtain ⟨a,x⟩ := ordered_inside h (k z) i
  obtain ⟨b,y⟩ := ordered_inside h (k r) j
  obtain ⟨s,u⟩ := ordered_inside h x m
  obtain ⟨t,v⟩ := ordered_inside h y n
  exact ⟨_,a,_,x,_,b,_,y,_,s,_,u,_,t,_,v,i,j,m,n,l⟩

theorem coupling_exact (o : Window V U X) (i : V.mem z U) (j : V.mem r U) :
    coupling V V.omega X z r ↔ StepBelow V V.omega (C V) z r := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,l,d⟩
    obtain ⟨a,x⟩ := Fragment.components o.basis.transitive i
    have s := (Fragment.components o.basis.transitive x).1
    have t := (Fragment.components o.basis.transitive (Fragment.components o.basis.transitive j).2).1
    exact (step_simple _ _ _ _ _).mpr ⟨l,(edge_pair _ _ _ _ _ _ _ _).mpr ((o.compare s t a).mp d)⟩
  rintro ⟨p,q,x,y,_,rfl,rfl,l,rfl,u,v,s,J,t,K,e,rfl,rfl,m⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  obtain ⟨a,x⟩ := Fragment.components o.basis.transitive i
  have s₀ := (Fragment.components o.basis.transitive x).1
  have t₀ := (Fragment.components o.basis.transitive (Fragment.components o.basis.transitive j).2).1
  exact ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,l,(o.compare s₀ t₀ a).mpr m⟩

end IU13B2.Dyadic.InternalTree.Loom
