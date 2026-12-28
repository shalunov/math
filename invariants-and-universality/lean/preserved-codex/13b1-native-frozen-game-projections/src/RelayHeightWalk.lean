import RelayHeightVerdict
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def indexedStep (V : ZFCModel.{0}) (R : V.obj → V.obj → V.obj → Prop) (p q : V.obj) :=
  ∃ n m x y, p = V.ordered n x ∧ q = V.ordered m y ∧ m = V.succ n ∧ R n x y

theorem indexedWalk {P : V.obj → V.obj → V.obj → Prop}
    (p : V.Product V.omega A T) (r : V.Rel T T R (indexedStep V P))
    (s : ∀ n x, V.mem n V.omega → V.mem x A → ∃ y, V.mem y A ∧ P n x y)
    (e : V.mem x A) :
    ∃ f, V.Map f V.omega A ∧ V.app f V.empty = x ∧
      ∀ n, V.mem n V.omega → P n (V.app f n) (V.app f (V.succ n)) := by
  obtain ⟨u,m,d⟩ := select r (by
    intro z h
    obtain ⟨n,y,i,j,rfl⟩ := (p _).mp h
    obtain ⟨w,b,k⟩ := s n y i j
    exact ⟨_,(product_entry p _ _).mpr ⟨V.laws.infinity.1.2 _ i,b⟩,n,_,y,w,rfl,rfl,rfl,k⟩)
  have init := (product_entry p _ _).mpr ⟨V.laws.infinity.1.1,e⟩
  obtain ⟨b,h,v⟩ := V.iterate m init
  have next (n y) (i : V.mem n V.omega) (w : V.app b n = V.ordered n y) :
      ∃ z, V.app b (V.succ n) = V.ordered (V.succ n) z ∧ P n y z := by
    obtain ⟨a,l,t,k,q,r,rfl,g⟩ := d _ (h.2 _ i).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (w.symm.trans q)
    exact ⟨_,(V.run_eval m h v _ i).trans r,g⟩
  have rows : ∀ n, V.mem n V.omega → ∃ y, V.app b n = V.ordered n y := by
    have d₁ : ∀ n, V.mem n V.omega → ∃ y z, V.atPair b n z ∧ z = V.ordered n y := by
      refine V.induct (V.env b) (fun s => ∃ y z, V.atPair (s 1) (s 0) z ∧ z = V.ordered (s 0) y)
        (by int16410) ⟨_,_,v.1,rfl⟩ ?_
      rintro n i ⟨y,z,k,t⟩
      obtain ⟨w,f,_⟩ := next n y i ((map_at h k).trans t)
      exact ⟨w,_,(h.2 _ (V.laws.infinity.1.2 _ i)).2,f⟩
    intro n i
    obtain ⟨y,z,k,t⟩ := d₁ _ i
    exact ⟨_,(map_at h k).trans t⟩
  obtain ⟨_,k⟩ := V.relate V.omega A (V.env b)
    (fun s => ∃ z, V.atPair (s 2) (s 0) z ∧ z = V.ordered (s 0) (s 1)) (by int16410)
  change V.Rel V.omega A _ (fun n y => ∃ z, V.atPair b n z ∧ z = V.ordered n y) at k
  obtain ⟨f,w,l⟩ := select k (by
    intro n i
    obtain ⟨y,o⟩ := rows _ i
    exact ⟨y,((product_entry p _ _).mp (o ▸ (h.2 _ i).1)).2,_,(h.2 _ i).2,o⟩)
  have a (n) (i : V.mem n V.omega) : V.app b n = V.ordered n (V.app f n) := by
    obtain ⟨_,t,z⟩ := l _ i
    exact (map_at h t).trans z
  refine ⟨f,w,(ordered_inj (M := V) ((a _ V.laws.infinity.1.1).symm.trans (map_at h v.1))).2,?_⟩
  intro n i
  obtain ⟨z,o,q⟩ := next _ _ i (a _ i)
  rwa [(ordered_inj (M := V) ((a _ (V.laws.infinity.1.2 _ i)).symm.trans o)).2]

end IU13B2.Dyadic.InternalTree.Loom
