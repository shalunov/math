import RelayJointResult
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

theorem ciEarlier (z a : Nat) :
    codesIn (fun V _ r => ∃ x v, r z = V.ordered x v ∧ V.mem x (r a)) := by
  apply ciChange (ciSome (ciSome (ciAnd (ciOrdered (z+2) 1 0) (ciMem 1 (a+2)))))
  intro V H h r k
  constructor
  · exact fun ⟨_,_,_,_,d⟩ => ⟨_,_,d⟩
  rintro ⟨_,_,i,j⟩
  obtain ⟨a,b⟩ := ordered_inside h (k z) i
  exact ⟨_,a,_,b,i,j⟩

theorem ciPrefix (p a q : Nat) :
    codesIn (fun V _ r => Bank13B2.Prefix V (r p) (r a) (r q)) := by
  apply ciChange (ciAll (ciIff (ciMem 0 (q+1)) (ciAnd (ciMem 0 (p+1)) (ciEarlier 0 (a+1)))))
  intro V H h r k
  exact ⟨fun t i => ⟨fun m => (t _ (h _ (k q) _ m)).mp m,
    fun m => (t _ (h _ (k p) _ m.1)).mpr m⟩,fun t i _ => t i⟩

theorem ciLocated (a R D x v u : Nat) :
    codesIn (fun V _ r => Located V (r a) (r R) (r R) (r D) (r x) (r v) (r u)) :=
  (ciAnd (ciMem x R) (ciAnd (ciMem x R) (ciAnd (ciMem x D) (ciAnd (ciEntry x a v) (ciPrefix x a
      u)))))

def drawnSheet (V : ZFCModel.{0}) (H a R D N : V.obj) :=
  ∀ v, V.mem v H → ∀ u, V.mem u H →
    (V.atPair N v u ↔ ∃ x, V.mem x H ∧ Located V a R R D x v u)

theorem ciDrawn : codesIn (fun V H r => drawnSheet V H (r 1) (r 2) (r 3) (r 0)) :=
  (ciAll (ciAll (ciIff (ciEntry (0+2) 1 0) (ciSome (ciLocated (1+3) (2+3) (3+3) 0 2
      1)))))

theorem ciLocatedAt : codesIn (fun V _ r =>
    Located V (r 1) (r 2) (r 2) (r 3) (r 0) (r 4) (r 5)) := ciLocated 1 2 3 0 4 5

noncomputable def asks {J : LocalProperty} (j : codesIn J) : List Formula :=
  [Classical.choose j,ex (Classical.choose j)]

theorem obtain_old (c : Collapse V H A U f forms) (h : V.isTrans H)
    {J : LocalProperty} (j : codesIn J) (l : ∀ φ ∈ asks j, φ ∈ forms)
    (r : Nat → V.obj) (i : ∀ n, V.mem (r n) A)
    (u : ∃ x, V.mem x H ∧ J V H (push x r)) :
    ∃ x, V.mem x A ∧ J V H (push x r) := by
  have t := fun {x} a => Classical.choose_spec j V H h (push x r)
    (in_push _ (fun n => c.hull.inside _ (i n)) a)
  obtain ⟨x,m,y⟩ := u
  obtain ⟨z,e,g⟩ := (inside_ex V A r _).mp ((c.hull.agreement _ (l _
    (List.mem_cons_of_mem _ List.mem_cons_self)) r i).mpr
      ((inside_ex V H r _).mpr ⟨x,m,(t m).mpr y⟩))
  exact ⟨_,e,(t (c.hull.inside _ e)).mp ((c.hull.agreement _ (l _ List.mem_cons_self)
    _ (in_push r i e)).mp g)⟩

end IU13B2.Dyadic.InternalTree.Loom
