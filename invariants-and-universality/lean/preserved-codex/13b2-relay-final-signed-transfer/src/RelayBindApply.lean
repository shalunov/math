import RelayBindMaster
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

theorem boundedRows.image (e : Inclusion V E) (w : Visible e G₀ G)
    (h : boundedRows V B Q K) : ∃ F, Visible e F (projectedHit V K G) := by
  obtain ⟨F,d⟩ := E.cut (e.j B) (push G₀ (E.env (e.j K)))
    (fun s => ∃ t, E.mem t (s 1) ∧ E.atPair (s 2) (s 0) t) (by int16410)
  change ∀ x, E.mem x F ↔ E.mem x (e.j B) ∧ ∃ t, E.mem t G₀ ∧ E.atPair (e.j K) x t at d
  refine ⟨F,?_⟩
  intro x
  rw [d]
  constructor
  · rintro ⟨b,t,i,z⟩
    obtain ⟨p,_,rfl⟩ := (e.members _ _).mp b
    obtain ⟨q,a,rfl⟩ := (w _).mp i
    exact ⟨p,⟨q,a,(e.graph _ _ _).mp z⟩,rfl⟩
  rintro ⟨p,⟨q,a,z⟩,rfl⟩
  exact ⟨(e.mem _ _).mpr (h.pair z).1,_,(w _).mpr ⟨q,a,rfl⟩,(e.graph _ _ _).mpr z⟩

theorem Serviced.candidate_lift [Countable V.obj] {t : GraphReader V}
    (h : Serviced V U J B R) (n : Count V U)
    (sys : System V P L T D₀ φ ψ) (c : Cut V P J Q)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (j : V.mem J V.omegaTwo) (o : V.mem V.empty J)
    (e : eachStep V Q L U B R t.observer r.observer J)
    (a : quickRead V B t.observer J) (v : V.mem p B) : consistentInputs sys c N r t U B R p := by
  obtain ⟨_,it⟩ := truncation sys.iter c
  have k : Cut V Q J Q := fun _ => ⟨fun m => ⟨m,((c _).mp m).2⟩,And.left⟩
  obtain ⟨q,K,m,f,z⟩ := h.master n it k j e o a v
  obtain ⟨G,g,b⟩ := generate (internalOrder (cut_order sys.iter.orderOn c)) m
  obtain ⟨l,u,d⟩ := z _ G g b
  let e' := checkInclusion N g
  have w : Visible e' (filterObj N g) G := filter_mem N g
  obtain ⟨F,y⟩ := f.image e' w
  exact ⟨G,g,F,visible_local e' y l,(y _).mpr ⟨_,u,rfl⟩,fun x i a₀ x₀ =>
    (visible_bits e' y).trans ((d x i a₀ x₀).trans (visible_bits e' w).symm)⟩

end IU13B2.Dyadic.InternalTree.Loom
