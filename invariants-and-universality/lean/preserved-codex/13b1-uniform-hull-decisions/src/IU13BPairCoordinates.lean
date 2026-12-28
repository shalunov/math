import IU13BPairPath

namespace IU13B1.PairedCuts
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

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior

open IU13B1.Gap

variable {B₁ D₀ g₁ h : V.obj}
variable (it : Iteration V P L T D₀)
    (oJ : V.Ordinal J) (sJ : V.sub J V.omegaTwo)
    (progress : Advances V P L A J) (ret : Retrieval V P L A)
    (pa : V.mem P A) (nw : V.Map w V.omega A)

theorem coordinates (m : V.Map g₁ V.omega S)
    (data : ∀ n, V.mem n V.omega → ∃ j q U, Entry V P L A J B (V.app g₁ n) n j q U)
    (sub : V.sub J V.omegaTwo) :
    ∃ f g h, V.Map f V.omega V.omegaTwo ∧ V.Map g V.omega P ∧ V.Map h V.omega (V.power B) ∧
      ∀ n, V.mem n V.omega →
        Entry V P L A J B (V.app g₁ n) n (V.app f n) (V.app g n) (V.app h n) := by
  obtain ⟨_,d⟩ := V.relate V.omega V.omegaTwo (V.env g₁) (fun v =>
    ∃ x y t, V.atPair (v 2) (v 0) x ∧ Rise.Record V x (v 0) (v 1) y t) (by unfold Rise.Record; int16410)
  obtain ⟨_,l⟩ := V.relate V.omega P (V.env g₁) (fun v =>
    ∃ x y t, V.atPair (v 2) (v 0) x ∧ Rise.Record V x (v 0) y (v 1) t) (by unfold Rise.Record; int16410)
  obtain ⟨_,k⟩ := V.relate V.omega (V.power B) (V.env g₁) (fun v =>
    ∃ x y t, V.atPair (v 2) (v 0) x ∧ Rise.Record V x (v 0) y t (v 1)) (by unfold Rise.Record; int16410)
  obtain ⟨f,mf,ef⟩ := select d (by
    intro n v
    obtain ⟨_,_,_,t,_,_,j,_⟩ := data _ v
    exact ⟨_,sub _ j.1,_,_,_,(m.2 n v).2,t⟩)
  obtain ⟨g,mg,eg⟩ := select l (by
    intro n v
    obtain ⟨_,_,_,t,_,_,⟨_,_,_,c,x,_⟩,_⟩ := data _ v
    exact ⟨_,((c _).mp x.1).1,_,_,_,(m.2 n v).2,t⟩)
  obtain ⟨h,mh,eh⟩ := select k (by
    intro n v
    obtain ⟨_,_,_,t,_,j,_⟩ := data _ v
    exact ⟨_,(V.laws.power_spec _ _).mpr j,_,_,_,(m.2 n v).2,t⟩)
  refine ⟨_,_,_,mf,mg,mh,?_⟩
  intro n v
  obtain ⟨_,_,_,r⟩ := data n v
  obtain ⟨_,xf,yf,a₀,t⟩ := ef n v
  obtain ⟨_,xg,yg,a₁,t₁⟩ := eg n v
  obtain ⟨_,xh,yh,a₂,t₂⟩ := eh n v
  have x : Rise.Record V (V.app g₁ n) n (V.app f n) xf yf := by rw [map_at m (x := n) a₀]; exact t
  have y : Rise.Record V (V.app g₁ n) n xg (V.app g n) yg := by rw [map_at m (x := n) a₁]; exact t₁
  have z' : Rise.Record V (V.app g₁ n) n xh yh (V.app h n) := by rw [map_at m (x := n) a₂]; exact t₂
  rw [(record_uniq x r.1).2.1,(record_uniq y r.1).2.2.1,(record_uniq z' r.1).2.2.2]
  exact r

end IU13B1.PairedCuts
