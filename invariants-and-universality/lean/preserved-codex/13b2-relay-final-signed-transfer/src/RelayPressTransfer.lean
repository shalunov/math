import RelayPressMeet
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

open IU13B1.Reflection

variable {sys : System V P L T D₀ φ ψ}
    {M₁ : Presentation (internalOrder sys.iter.orderOn)} {g₁ : Generic (internalOrder sys.iter.orderOn) G}
    {D₁ : (extension M₁ g₁).obj}

theorem ActualRows.fail_at (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V)
    (i : Grid V π) (k : V.mem a V.omegaTwo)
    {A : (extension M₁ g₁).obj} (s : Cross.Stage V P L T D₀ Q N a)
    (j : Inclusion (s.world g₁) (extension M₁ g₁))
    (w : ∀ x, j.j ((checkInclusion s.site (s.before g₁)).j x) = (checkInclusion M₁ g₁).j x)
    {B : (s.world g₁).obj}
    (r : (s.world g₁).Rel (C (s.world g₁)) (C (s.world g₁)) B
      (fun x y => (extension M₁ g₁).atPair A (j.j x) (j.j y)))
    (d : rowDenial (extension M₁ g₁) A D₁ ((checkInclusion M₁ g₁).j π)
      ((checkInclusion M₁ g₁).j a) l) :
    ¬ fixedSigns (s.world g₁) B l := by
  let u := checkInclusion s.site (s.before g₁)
  let v := checkInclusion M₁ g₁
  let E := extension M₁ g₁
  rintro ⟨f,z,b,c,g,h,b₀,c₀,m⟩
  obtain ⟨x,y⟩ := packedTests.exists_code (grid_up i u) g h b₀ c₀
  have id := t.at_cut hc k s.left s.site (s.before g₁) j w
  have p : E.mem (v.j a) E.omegaTwo :=
    (show v.j V.omegaTwo = E.omegaTwo from full_omega_two sys hc M₁ g₁) ▸ (v.mem _ _).mpr k
  apply d (j.j x)
  · rw [id]
    exact (j.mem _ _).mpr y.2.2.2.2.1
  have h₁ := y.up j (grid_up i u)
  rw [show j.j (u.j π) = _ from w π] at h₁
  exact ⟨_,_,_,_,_,id ▸ (t.rows.graph.2 _ p).2,h₁,(bothDiagrams.image j g r).mpr m⟩

end IU13B2.Dyadic.InternalTree.Loom
