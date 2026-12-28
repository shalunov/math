import RelayShelfLaws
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

theorem freePrefix.local [Countable V.obj] (h : freePrefix V U P L l)
    (M : Presentation O) (g : Generic O G) :
    let e := checkInclusion M g
    let E := extension M g
    ∀ F, LocalFilter E (e.j P) (e.j L) (e.j U) (SetOf E F) →
      ∃ Y, forcingPair E (e.j U) Y (e.j P) (e.j L) F ∧ E.mem E.omega Y ∧
        E.AtMost Y (e.j U) ∧ ∀ θ ∈ l, Sat E Y (push F (push E.omega (E.env E.omega))) θ := by
  intro e E F w
  have t := trans_image e h.trans
  have p := (e.mem _ _).mpr h.carrier
  have q := (e.mem _ _).mpr h.edges
  have j : E.mem ((e.j ∘ V.env V.omega) 0) (e.j U) := (e.mem _ _).mpr h.omega
  have a := labelLaws.supply t p j (fun _ b => (carry_sat e _ _ _).mpr (h.labels _ b))
  obtain ⟨Y,k⟩ := labelSupply.full t p q (carry_order e h.order) a w
  obtain ⟨d,m⟩ := k.record
  have b := (m.recover t p q (carry_order e h.order) w).2
  refine ⟨Y,k,k.sub _ (e.natural ▸ (e.mem _ _).mpr h.omega),b,?_⟩
  intro θ i
  obtain ⟨q₀,i₀⟩ := w.inhabited
  obtain ⟨x,x₀,rfl⟩ := (e.members _ _).mp (w.inside _ i₀).1
  by_contra n
  have z : finiteSlots (V.env V.omega) := ⟨[V.omega],fun _ => List.mem_cons_self⟩
  have r : negReading E θ (e.j U) (e.j P) (e.j L) (e.j x) (e.j V.omega)
      (e.j ∘ V.env V.omega) F Y d := by
    refine ⟨⟨i₀,w⟩,m,?_⟩
    change ¬ Sat E Y (push F (push (e.j V.omega) (E.env (e.j V.omega)))) θ
    rwa [e.natural]
  obtain ⟨B',Y',d',⟨_,k'⟩,f,v⟩ := bring_down M g z h.small h.trans h.carrier h.edges
    x₀ h.omega (fun _ => h.omega) r
  exact v (h.universal Y' B' (f.recover h.trans h.carrier h.edges h.order k').1 _ i)

end IU13B2.Dyadic.InternalTree.Loom
