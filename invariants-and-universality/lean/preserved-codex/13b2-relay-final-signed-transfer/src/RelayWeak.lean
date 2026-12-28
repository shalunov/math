import RelayPass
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

def hasStart (V : ZFCModel.{0}) (H o z : V.obj) :=
  ∃ X, V.mem X H ∧ (∀ x, V.mem x H → (V.mem x X ↔ V.sub x o)) ∧
    ∃ p, V.mem p H ∧ innerAssignment V H o z X p

theorem start_code : portableLaw hasStart :=
  ciSome (ciAnd (ciAll (ciIff (ciMem 0 1) (ciSub 0 2))) (ciSome (ciAssignment 2 3 1 0)))

theorem start_ambient (h : SetAlgebra V H) (sub : allSubsets V H)
    (t : V.mem (omegaTower V 4) H) : hasStart V H V.omega V.empty := by
  obtain ⟨X,m,P,j,c,w⟩ := bank_ambient h sub t
  have ch : V.mem (C V) H := down_tower h.trans (down_tower h.trans (down_tower h.trans t))
  have eq : X = C V := by
    apply V.laws.ext
    exact fun _ => ⟨fun b => (V.laws.power_spec _ _).mpr ((c _ (h.trans _ m _ b)).mp b),
      fun b => (c _ (h.trans _ ch _ b)).mpr ((V.laws.power_spec _ _).mp b)⟩
  subst X
  obtain ⟨p,a,_⟩ := weakest V
  have i := h.trans _ t _ (first_bound _ ((pres V).valid _ |>.mpr a))
  obtain ⟨g,r,⟨D,⟨f,q,y⟩,d⟩,e⟩ := a
  have l : V.mem D H := by
    apply sub _ m
    intro x b
    obtain ⟨_,s⟩ := (d x).mp b
    obtain ⟨_,_,k,_,z⟩ := g _ s
    exact (ordered_inj (M := V) z).1.symm ▸ k
  obtain ⟨_,u,v⟩ := h.product l (down_tower h.trans (n := 0) m)
  have f₀ : V.mem f H := by
    apply sub _ u
    intro x b
    obtain ⟨_,p,rfl⟩ := q.1 _ b
    exact (product_entry v _ _).mpr ⟨p,(q.2 _ p).1⟩
  exact ⟨_,m,c,p,i,g,r,⟨D,l,⟨f,f₀,q,y⟩,d⟩,e⟩

theorem entry_start (r : FirstTrace.Roster V U X P)
    (b : hasStart V U V.omega V.empty) : ∃ p, V.mem p P := by
  obtain ⟨Y,j,m,p,i,k⟩ := b
  have eq : Y = X := by
    apply V.laws.ext
    intro x
    rw [r.points]
    constructor
    · intro d
      have h := r.model.transitive _ j _ d
      exact ⟨h,(V.laws.power_spec _ _).mpr ((m x h).mp d)⟩
    exact fun a => (m x a.1).mpr ((V.laws.power_spec _ _).mp a.2)
  exact ⟨_,(r.entries p).mpr ((inner_condition i).mp (eq ▸ k))⟩

end IU13B2.Dyadic.InternalTree.Loom
