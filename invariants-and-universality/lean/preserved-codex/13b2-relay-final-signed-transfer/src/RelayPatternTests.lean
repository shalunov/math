import RelayPatternSelected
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

theorem ciSignal : codesIn (fun V _ r => Wire V (r 18) (r 0) (r 1) (r 2) (r 3)) := by
  apply ciChange (ciSome (ciSome (ciAnd (ciOrdered 1 2 3)
    (ciAnd (ciOrdered 0 4 5) (ciEntry 20 1 0)))))
  intro V H h r m
  constructor
  · exact fun ⟨x,_,y,_,b⟩ => ⟨x,y,b⟩
  rintro ⟨x,y,b⟩
  have u := Fragment.components h (h _ (m 18) _ b.2.2)
  exact ⟨x,u.1,y,u.2,b⟩

noncomputable def machineQueries : List Formula :=
  (List.range 24).map (fun j => .eq 0 (j+7)) ++
    [.mem 0 16,(ciEntry 17 0 1).choose,ciSignal.choose,(ciEntry 27 0 1).choose]

def five (x y z t u : V.obj) : Fin 5 → V.obj := ![x,y,z,t,u]

theorem five_valid {J : V.obj → Prop} (i : J x) (j : J y) (k : J z) (l : J t) (m : J u) :
    ∀ n, J (five (V := V) x y z t u n) := by
  intro n
  fin_cases n
  · exact i
  · exact j
  · exact k
  · exact l
  exact m

theorem probeSlots (r : GraphReader V) (π z : V.obj) (u : Fin 5 → V.obj) (P L : V.obj) :
    finiteSlots (entryLine u P L (refArgs V r π z)) := by
  have t := (graph_slots r π z V.empty V.empty).two V.empty V.empty
  exact ((((((t.prepend L).prepend P).prepend (u 4)).prepend (u 3)).prepend (u 2)).prepend (u 1)).prepend (u 0)

end IU13B2.Dyadic.InternalTree.Loom
