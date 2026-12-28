import RelaySeamActual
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

variable {sys : System V P L T D₀ φ ψ} {c₀ : Cut V P J Q}
variable {N' : Presentation (internalOrder (cut_order sys.iter.orderOn c₀))}
variable {σ : Fin 24 → V.obj} {r : GraphReader V}

def closedEdge (V : ZFCModel.{0}) (P L j : V.obj) :=
  NoLast V j → ∀ p, V.mem p P → ∀ q, V.mem q P → early V q j →
    (∀ i, V.mem i j → ∀ u, V.mem u P → Bank13B2.Prefix V q i u → V.atPair L p u) →
    V.atPair L p q

theorem ciNoLast (j : Nat) : codesIn (fun V _ s => NoLast V (s j)) := by
  apply ciChange (ciBall j (ciBex (j+1) (ciSucc 1 0)))
  exact fun V _ _ _ _ =>
    ⟨fun t x h => by obtain ⟨y,n,k⟩ := t x h; change y = V.succ x at k; rw [← k]; exact n,
      fun t x h => ⟨_,t x h,rfl⟩⟩

theorem ciClosedEdge (P L j : Nat) :
    codesIn (fun V _ s => closedEdge V (s P) (s L) (s j)) :=
  ciImp (ciNoLast j) (ciBall P (ciBall (P+1) (ciImp (ciShortSupport 0 (j+2))
    (ciImp (ciBall (j+2) (ciBall (P+3)
      (ciImp (ciPrefix 2 1 0) (ciEntry (L+4) 3 0)))) (ciEntry (L+2) 1 0)))))

theorem site_closes (N : Presentation (internalOrder (cut_order sys.iter.orderOn c₀)))
    (j : V.mem J V.omegaTwo) (u : V.sub i J) : closedEdge V N.carrier N.edges i := by
  rw [cut_carrier (sys := sys) (c₀ := c₀) N]
  intro b p m q n e k
  have w := (c₀ _).mp n
  have o := sys.iter.order
  apply (cut_pairs (sys := sys) (c₀ := c₀) N m n).mpr
  apply (o _ _ ((c₀ p).mp m).1 w.1).mpr
  intro x a y
  have d := b x (e _ ⟨a,y⟩)
  obtain ⟨r,l⟩ := prefix_exists V q (V.succ x)
  have t := prefix_inside sys.iter c₀ n (V.laws.omegaTwo_spec.1.1.1 _ j _ (u _ d)) l
  have z := (cut_pairs (sys := sys) (c₀ := c₀) N m t).mp (k _ d _ t l)
  have h' : V.atPair r x a := (l _).mpr ⟨y,x,a,rfl,(V.mem_succ _ _).mpr (.inr rfl)⟩
  exact (o _ _ ((c₀ p).mp m).1 ((c₀ _).mp t).1).mp z _ _ h'

end IU13B2.Dyadic.InternalTree.Loom
