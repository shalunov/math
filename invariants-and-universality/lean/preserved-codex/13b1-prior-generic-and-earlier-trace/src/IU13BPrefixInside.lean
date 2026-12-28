import IU13BPrefixChart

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


theorem early_mono (l : V.sub i k) (h : early V p i) : early V p k :=
  fun _ m => l _ (h _ m)

theorem initial_twice (l : V.sub i k) (h : Initial V F k U) (r : Initial V F i X) :
    Initial V U i X := by
  intro z
  rw [r,h]
  exact ⟨fun m => ⟨⟨m.1,early_mono l m.2⟩,m.2⟩,fun m => ⟨m.1.1,m.2⟩⟩

theorem slot_before (h : Initial V F k U) (o : V.Ordinal k) (r : V.mem i k) :
    Slot V U V.omega i H v ↔ Slot V F V.omega i H v := by
  obtain ⟨X,m⟩ := initial V F i
  rw [slot_value (initial_twice (o.1 _ r) h m),slot_value m]
  constructor
  · rintro ⟨a,b,l,d₁,z,t⟩
    exact ⟨a,b,((h _).mp l).1,d₁,z,t⟩
  rintro ⟨a,b,l,d₁,z,t⟩
  exact ⟨_,_,(h _).mpr ⟨l,early_mono (Wadge.sub_succ o r) z⟩,d₁,z,t⟩

def BeforeCut (V : ZFCModel.{0}) (W j c k : V.obj) :=
  ∀ x u, V.mem x W → V.mem x c → V.atPair j x u → V.mem u k

theorem read_before (h : Initial V F k U) (o : V.Ordinal k)
    (b' : BeforeCut V W j c k) (l : V.mem i c) :
    ReadSlot V U V.omega P W f j B i v ↔ ReadSlot V F V.omega P W f j B i v := by
  constructor
  · rintro ⟨m,x,y,i',a,H,t,g⟩
    exact ⟨m,x,y,i',a,H,t,(slot_before h o (b' _ _ m l i')).mp g⟩
  rintro ⟨m,x,y,i',a,H,t,g⟩
  exact ⟨m,x,y,i',a,H,t,(slot_before h o (b' _ _ m l i')).mpr g⟩

theorem chart_before (h : Initial V F k U) (o : V.Ordinal k) (r : V.Ordinal D)
    (b' : BeforeCut V W j c k) (ct : V.isTrans c) (su : V.sub c D)
    (x : Chart V U V.omega P W f j D K B) (y : Chart V F V.omega P W f j D K Y) :
    Same V B Y c := by
  obtain ⟨a,q,s⟩ := y
  have prefixSolution : Solves V program a K c B :=
    ⟨x.subset,fun i l v k' => (x.eqn (su _ l) k').trans
      ((read_before h o b' l).trans (compute q).symm)⟩
  exact fun _ l v => compare (causal V a D K) r prefixSolution ct s r.1 (su _ l) l (su _ l) v

end IU13B1.Causal
