import IU13BCausalAbsolute

namespace IU13B1.Causal
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}
variable {δ : Rule}
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable {Ω₁ : IU11121.Forcing.Order V.toSets} {M₁ : Presentation Ω₁}
variable {h : V.obj}

theorem history (m : V.Map f A U) (P W B i : V.obj) : ∃ H, History V P W f B i H := by
  obtain ⟨H,r⟩ := V.cut U (push P (push W (push f (push B (V.env i)))))
    (fun s => ∃ p, V.mem p (s 1) ∧ V.atPair (s 3) p (s 0) ∧ early V p (s 5) ∧
      Pass V (s 2) (s 4) p) (by unfold early support Pass; int16410)
  refine ⟨H,fun z => (r z).trans ?_⟩
  apply and_iff_right_of_imp
  rintro ⟨p,_,v,_⟩
  change V.atPair f p z at v
  exact (map_at m v) ▸ (m.2 _ (pair_at m v)).1

theorem history_eq (h : History V P W f B i H) (k : History V P W f B i K) :
    H = K := V.laws.ext _ _ fun z => (h z).trans (k z).symm

theorem initial_eq (h : Initial V F i H) (k : Initial V F i K) :
    H = K := V.laws.ext _ _ fun z => (h z).trans (k z).symm

theorem slot_value (h : Initial V F i X) :
    Slot V F V.omega i H v ↔
      ∃ r u, V.mem r F ∧ V.atPair r i u ∧ early V r (V.succ i) ∧
        StepBelow V V.omega (C V) (interpret V X u) (interpret V H v) := by
  constructor
  · rintro ⟨Y,t,r,u,l,k,z,g⟩
    obtain rfl := initial_eq h t
    exact ⟨_,_,l,k,fun j p => (V.mem_succ _ _).mpr (z j p),tests_iff.mp g⟩
  rintro ⟨r,u,l,k,z,g⟩
  exact ⟨_,h,_,_,l,k,fun j p => (V.mem_succ _ _).mp (z j p),tests_iff.mpr g⟩

end IU13B1.Causal
