import RelayClockCert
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

theorem successor_agree {c : Collapse V H A U f forms} {d : Cross.Stage V P L T D₀ X Y b}
    (h : boundedRows V A X N) (n : namesRows V A f X N τ)
    (r : successorRows c d R a τ K) (r' : successorRows c d R a τ K')
    (v : boundedRows V A Y K) (v' : boundedRows V A Y K') (p : V.obj) :
    necessary V P L p (agrees V R K' K) := by
  intro o G g _ u _
  have g' : Generic (internalOrder d.it.orderOn) G := g
  obtain ⟨W⟩ := stock_exists (d.world g')
  by_cases i : V.mem u A
  · have m := before_visible (d := d) h n (d.before g')
    rw [← v.cut G,← v'.cut G]
    exact (r g' _ m W u i).symm.trans (r' g' _ m W u i)
  constructor
  · rintro ⟨_,_,t⟩
    exact (i (v.pair t).1).elim
  rintro ⟨_,_,t⟩
  exact (i (v'.pair t).1).elim

theorem stepCert.move (e : stepCert V P L A U f ρ Ω z a p N)
    (m : ∀ (o : OrderOn V P L) (G : Set V.obj), Generic (internalOrder o) G → q ∈ G → p ∈ G)
    (i : V.sub (V.succ a) j)
    (d : Cut V P j Z) (y : necessary V P L q (agrees V Z N K)) :
    stepCert V P L A U f ρ Ω z a q K := by
  obtain ⟨b,_,_,Q,R,X,Y,N₀,τ,B,N',k,rfl,rfl,c,h,x,t,r,g,l,s,j₀,j₁⟩ := e
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,k,rfl,rfl,c,h,x,t,r,g,l,s,?_,?_⟩
  · intro o G u w p e
    have v := cut_inside c h (fun _ k => (V.mem_succ _ _).mpr (.inl k)) _ e
    exact (y _ _ u w _ (cut_inside h d i _ v)).trans (j₀ o G u (m _ _ u w) p e)
  intro o G u w p e
  exact (y _ _ u w _ (cut_inside h d i _ e)).trans (j₁ o G u (m _ _ u w) p e)

end IU13B2.Dyadic.InternalTree.Loom
