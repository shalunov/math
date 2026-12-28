import RelayFallenNamesLaws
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

open IU11121.Hull

structure labelSupply (V : ZFCModel.{0}) (U P : V.obj) : Prop where
  old : ∀ x, V.mem x U → ∃ u, V.mem u U ∧ Checked V P x u
  filter : ∃ N, V.mem N U ∧ genericLabel V P N

theorem labelLaws.supply (h : V.isTrans U) (p : V.mem P U) (s : V.mem (r₀ 0) U)
    (m : ∀ θ ∈ labelLaws, Sat V U r₀ θ) : labelSupply V U P := by
  have f (j) : V.mem ((r₀ ∘ (fun _ : Nat => 0)) j) U := s
  constructor
  · intro x i
    have b := (renamed_sat _ _ _ _ _).mp (m _ List.mem_cons_self)
    obtain ⟨u,j,a⟩ := (inside_ex _ _ _ _).mp (b _ p _ i)
    obtain ⟨T,k,v⟩ := (inside_ex _ _ _ _).mp a
    have w := in_push _ (in_push _ (in_push _ (in_push _ f p) i) j) k
    exact ⟨u,j,T,(ciOldName.choose_spec V _ h _ w).mp v⟩
  have b := (renamed_sat _ _ _ _ _).mp (m _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨N,i,a⟩ := (inside_ex _ _ _ _).mp (b _ p)
  obtain ⟨T,j,v⟩ := (inside_ex _ _ _ _).mp a
  have w := in_push _ (in_push _ (in_push _ f p) i) j
  obtain ⟨y,t,z⟩ := ((ciRowsForFilter 2 1 0).choose_spec V _ h _ w).mp v
  exact ⟨N,i,t,fun _ _ q => ⟨T,y,z _ _ q⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
