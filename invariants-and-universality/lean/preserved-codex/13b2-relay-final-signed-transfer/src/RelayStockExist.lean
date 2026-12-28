import RelayStockHolder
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


theorem housing_true (V : ZFCModel.{0}) (s : Nat → V.obj) : housingLaw.holds V.mem s := by
  intro i C
  obtain ⟨H,d,b⟩ := sheetPool.make V i C
  apply (holds_ex _ _ _).mpr
  refine ⟨H,(holds_both _ _ _ _).mpr ⟨?_,fun _ k => b _ d.2.1 _ k⟩⟩
  apply (renamed _ _ _ _).mpr
  have z : finiteSlots (push H (push C (push i s)) ∘ (fun j => if j ≤ 2 then j else 0)) := by
    refine ⟨[H,C,i],?_⟩
    rintro (_|_|_|j)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [Function.comp_apply,ite_eq_right (show ¬ j+3 ≤ 2 from by omega)]
    exact List.mem_cons_self
  exact (finiteSlots.full (ciHousing 2 1 0) z).mpr d.housingOf

theorem housing_inside (t : V.isTrans U) (b : V.mem i U) (m : V.mem C₀ U)
    (n : Sat V U r₀ housingLaw) :
    ∃ H, oldSupply V U C₀ H ∧ housing V i C₀ H := by
  obtain ⟨H,j,q⟩ := (inside_ex _ _ _ _).mp (n i b C₀ m)
  obtain ⟨k,r⟩ := (inside_both _ _ _ _ _).mp q
  have z : ∀ x, V.mem ((push H (push C₀ (push i r₀)) ∘ (fun j => if j ≤ 2 then j else 0)) x) U := by
    rintro (_|_|_|x)
    · exact j
    · exact m
    · exact b
    simp only [Function.comp_apply,ite_eq_right (show ¬ x+3 ≤ 2 from by omega)]
    exact j
  have p : housing V i C₀ H :=
    ((ciHousing 2 1 0).choose_spec V _ t _ z).mp ((renamed_sat _ _ _ _ _).mp k)
  exact ⟨H,⟨j,p.1,p.2.1,fun _ v s => r _ v (fun _ _ => s _)⟩,p⟩

end IU13B2.Dyadic.InternalTree.Loom
