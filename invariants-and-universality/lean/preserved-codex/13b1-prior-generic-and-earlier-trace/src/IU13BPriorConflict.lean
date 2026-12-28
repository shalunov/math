import IU13BPriorEqualPast

namespace IU13B1.Prior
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


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {yes : Bool} {p' h' x' y' : V.obj}

variable {N₁ : ZFCModel.{0}}
variable (z : Generic Ω Z) (g : Generic Ω' G)
variable (l : Inclusion (extension M z) N₁) (e : Inclusion (extension B₀ g) N₁)
variable (co : ∀ x, e.j ((checkInclusion B₀ g).j x) = (compose (checkInclusion M z) l).j x)

def Conflict (M : Presentation Ω) (N : Presentation Ω') (z : Generic Ω Z) (g : Generic Ω' G)
    (l : Inclusion (extension M z) N₁) (e : Inclusion (extension N g) N₁)
    (A W f j ξ β i u : V.obj) :=
  let L := extension M z
  let R := extension N g
  let a := checkInclusion M z
  let b := checkInclusion N g
  ∃ F Y₀ Y₁,
    Initial L (filterObj M z) (a.j i) F ∧ Thin L (a.j A) (a.j f) F Y₀ ∧
    InducedBelow M z M.carrier A W f ξ i Y₀ ∧
    InducedBelow N g M.carrier A W f β i Y₁ ∧
    l.j Y₀ = e.j Y₁ ∧
    l.j (interpret L F (a.j u)) = e.j (interpret R Y₁ (b.j (V.app f u))) ∧
    (∀ D : Stock N₁, Triple D (l.j (interpret L F (a.j u)))) ∧
    ¬(Causal.Slot R (filterObj N g) R.omega (b.j (V.app j i)) Y₁ (b.j (V.app f u)) ↔
      Causal.Slot L (filterObj M z) L.omega (a.j i) F (a.j u))

include co w₀ tr in
theorem conflicting (shape : ∀ x, V.mem x M.carrier → V.mem x A → Hulls.Packet V A d x)
    (cp : Captured M z A f d)
    (full : Rows M z M.carrier A W ξ = Reading.Trace V A Z)
    (fault : Fault M B₀ z g A W β q i u) :
    Conflict M B₀ z g l e A W f j ξ β i u := by
  let L := extension M z
  let a' := checkInclusion M z
  obtain ⟨mp,ma,wi,slot,fit,vote₀,no⟩ := fault
  obtain ⟨id,ia,ua⟩ := (shape q mp ma).location _ _ slot
  obtain ⟨F,ini⟩ := initial L (filterObj M z) (a'.j i)
  obtain ⟨Y₀,_,ind⟩ := past (B₀ := M) w₀ z i ξ
  obtain ⟨Y₁,ind',val⟩ := on_short w₀ tr g wi ua
  have k := earlier w₀.main.collapse.maps.1 (fun p _ v _ => by rw [full]; exact and_iff_right v) ini ind
  obtain ⟨B⟩ := stock_exists L
  obtain ⟨legal,test⟩ := vote₀ F ini
  have eq := cp i ia id F Y₀ ini k q u mp slot ua B (legal B)
  have same := equal_past z g l e co fit full ind ind'
  refine ⟨F,Y₀,Y₁,ini,k,ind,ind',same,?_,fun D => triple_up l D (legal B),
    fun r => no (val.trans (r.trans test))⟩
  rw [←eq,interpret_lift l,interpret_lift e,same,co]
  rfl

end IU13B1.Prior
