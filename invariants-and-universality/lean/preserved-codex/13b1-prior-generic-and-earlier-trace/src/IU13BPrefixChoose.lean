import IU13BPrefixAllowed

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
variable {N : V.obj} {α γ Λ : V.obj} {φ₀ ψ₀ : Formula}

open IU11121.Forcing.Syntax
variable {F' o' i' j' v' d' E₀ K₀ : V.obj}

variable {W' K' : V.obj}


def TaskAt (V : ZFCModel.{0}) (φ : Formula) (P L T D o b E W f j d K p m w : V.obj) :=
  ∃ i x v, V.mem i W ∧ V.atPair j i m ∧ V.atPair p i x ∧ V.atPair f x v ∧
    Ticket V φ P L T D o b E W f j d K i m v w

theorem taskF (φ : Formula) (P L T D o b E W f j d K p m w : Nat) :
    Uniform (fun V s => TaskAt V φ (s P) (s L) (s T) (s D) (s o) (s b) (s E) (s W) (s f) (s j) (s d) (s K) (s p) (s m) (s w)) := by
  unfold TaskAt
  repeat first | apply ticketF | apply memF | apply SyntaxAll.entryF | apply exF | apply con

def ChosenAt (V : ZFCModel.{0}) (φ : Formula) (P L T D E W f j d K p t q : V.obj) :=
  ∃ B, V.sub B t ∧ V.Map q B (options V T) ∧
    (∀ m, V.mem m B → TaskAt V φ P L T D V.omega V.empty E W f j d K p m (V.app q m)) ∧
    ∀ m w, V.mem m t → TaskAt V φ P L T D V.omega V.empty E W f j d K p m w → V.mem m B

theorem choose (sys : System V P L T D φ ψ) (E W f j d K p t : V.obj) :
    ∃ q, ChosenAt V φ P L T D E W f j d K p t q := by
  let s := push P (push L (push T (push D (push V.omega (push V.empty (push E (push W (push f (push j (push d (push K (V.env p))))))))))))
  obtain ⟨A,r⟩ := V.relate t (options V T) s
    (fun u => TaskAt V φ (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9) (u 10) (u 11) (u 12) (u 13) (u 14) (u 0) (u 1))
    (localD (taskF φ 5 6 7 8 9 10 11 12 13 14 15 16 17 0 1) V)
  change V.Rel t (options V T) A (TaskAt V φ P L T D V.omega V.empty E W f j d K p) at r
  obtain ⟨B,b⟩ := V.cut t (V.env A) (fun u => ∃ w, V.atPair (u 1) (u 0) w) (by int16410)
  change ∀ m, V.mem m B ↔ V.mem m t ∧ ∃ w, V.atPair A m w at b
  obtain ⟨R,z⟩ := V.relate B (options V T) (V.env A)
    (fun u => V.atPair (u 2) (u 0) (u 1)) (by int16410)
  change V.Rel B (options V T) R (V.atPair A) at z
  obtain ⟨q,mq,h⟩ := select z (by
    intro m l
    obtain ⟨_,w,u⟩ := (b _).mp l
    obtain ⟨_,_,_,k,c⟩ := r.1 _ u
    obtain ⟨rfl,rfl⟩ := ordered_inj c
    exact ⟨_,k,u⟩)
  refine ⟨q,B,fun _ u => ((b _).mp u).1,mq,fun m u =>
    (r.2 _ _ ((b _).mp u).1 (mq.2 _ u).1).mp (h _ u),?_⟩
  intro m w u h'
  have l : V.mem w (options V T) := by
    obtain ⟨_,_,_,_,_,_,_,ticket'⟩ := h'
    exact ticket'.bounded sys
  exact (b _).mpr ⟨u,_,(r.2 _ _ u l).mpr h'⟩

end IU13B1.Causal
