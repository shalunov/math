import IU13BPrefixPast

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
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {U₀ ρ₀ f₀ f' u' g' z' C' B' τ' t' U' : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable {V' : ZFCModel.{0}} (e : Inclusion V V')
variable {x₁ y₂ c₁ z₂ E₂ : V'.obj}


theorem read_up (m : V.Map f A U) :
    ReadSlot V' (e.j F) V'.omega (e.j P) (e.j W) (e.j f) (e.j j) (e.j B) (e.j i) (e.j v) ↔
    ReadSlot V F V.omega P W f j B i v := by
  constructor
  · rintro ⟨a,l,w,y,z',H,h,g⟩
    obtain ⟨i₀,k,x,b,rfl⟩ := Large.Emb.Eval.old_edge e y
    obtain rfl := e.inj _ _ b
    obtain ⟨_,u,r,d,rfl⟩ := Large.Emb.Eval.old_edge e z'
    obtain rfl := e.inj _ _ d
    obtain ⟨I,s⟩ := history m P W B i₀
    obtain rfl := history_eq (history_up e s) h
    exact ⟨(e.mem _ _).mp a,_,_,x,r,_,s,(slot_up e).mp g⟩
  rintro ⟨a,k,u,y,z',H,h,g⟩
  exact ⟨(e.mem _ _).mpr a,_,_,(e.graph _ _ _).mpr y,(e.graph _ _ _).mpr z',_,
    history_up e h,(slot_up e).mpr g⟩

theorem Chart.subset (ch : Chart V F o P W f j D K B) : V.sub B K := by
  obtain ⟨_,_,l⟩ := ch
  exact l.1

theorem Chart.lift (ch : Chart V F V.omega P W f j D K B) (m : V.Map f A U) :
    Chart V' (e.j F) V'.omega (e.j P) (e.j W) (e.j f) (e.j j) (e.j D) (e.j K) (e.j B) := by
  obtain ⟨a,h⟩ := pack V' (e.j F) V'.omega (e.j P) (e.j W) (e.j f) (e.j j)
  refine ⟨a,h,(transferSub e _ _).mpr ch.subset,?_⟩
  intro i l v k
  obtain ⟨x,u,w,rfl,rfl⟩ := Large.Emb.Eval.old_edge e k
  exact (e.graph _ _ _).trans ((ch.eqn ((e.mem _ _).mp l) w).trans
    ((read_up e m).symm.trans (compute h).symm))

end IU13B1.Causal
