import RelayBounds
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

theorem ciMap (f a b : Nat) :
    codesIn (fun V _ r => V.Map (r f) (r a) (r b)) := by
  apply ciChange (ciAnd (ciGraph a b f) (ciAnd (ciFunctional f)
    (ciBall a (ciBex (b+1) (ciEntry (f+2) 1 0)))))
  intro V H _ r _
  constructor
  · rintro ⟨g,w,t⟩
    have eq (i j) (v : V.atPair (r f) i j) :=
      V.laws.application _ _ _ v (fun k u => w i k j u v)
    constructor
    · intro x m
      obtain ⟨i,j,u,_,rfl⟩ := g _ m
      exact ⟨_,u,congrArg (V.ordered i) (eq _ _ m).symm⟩
    intro i m
    obtain ⟨j,k,b⟩ := t i m
    rw [eq i j b]
    exact ⟨k,b⟩
  intro m
  refine ⟨?_,fun _ _ _ l t => (map_at m l).symm.trans (map_at m t),
    fun i k => ⟨_,m.2 i k⟩⟩
  intro t k
  obtain ⟨i,p,rfl⟩ := m.1 _ k
  exact ⟨_,_,p,(m.2 i p).1,rfl⟩

theorem ciInjection (f a b : Nat) : codesIn (fun V _ r =>
    V.Map (r f) (r a) (r b) ∧ V.InjOn (r f) (r a)) := by
  apply ciChange (ciAnd (ciMap f a b)
    (ciBall a (ciBall (a+1) (ciBall (b+2)
      (ciImp (ciEntry (f+3) 2 0) (ciImp (ciEntry (f+3) 1 0) (ciEq 2 1)))))))
  intro V H _ r _
  apply and_congr_right
  intro m
  constructor
  · intro t i j l n e
    have d := (m.2 i l).2
    rw [e] at d
    exact t i l j n _ (m.2 j n).1 d (m.2 j n).2
  exact fun t i l j n _ _ v u => t i j l n ((map_at m v).trans (map_at m u).symm)

theorem ciDomain (a p : Nat) :
    codesIn (fun V _ r => ∀ x, V.mem x (r a) ↔ Has V (r p) x) := by
  apply ciChange (ciAll (ciIff (ciMem 0 (a+1)) (ciHas (p+1) 0)))
  intro V H h r m
  constructor
  · intro t x
    constructor
    · exact fun w => (t _ (h _ (m a) _ w)).mp w
    rintro ⟨y,w⟩
    exact (t _ (Fragment.components h (h _ (m p) _ w)).1).mpr ⟨_,w⟩
  exact fun t x _ => t x

theorem ciEventual (o x : Nat) :
    codesIn (fun V _ r => Eventual V (r o) (r x)) :=
  ciBex o (ciBall (o+1) (ciImp (ciNot (ciMem 0 1))
    (ciIff (ciMem 0 (x+2)) (ciMem 1 (x+2)))))

end IU13B2.Dyadic.InternalTree.Loom
