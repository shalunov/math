import IU13BPriorClip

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

def fenced (φ : Formula) := clip 0 (IU11121.Extension.rename Nat.succ φ)

theorem relativize (c : Fragment.Collapse V H A U f l₀)
    (h : V.isTrans H) (ta : V.mem T A) (ea : Certificate.Inside V A env)
    (l : fenced φ ∈ l₀) :
    Candidate.Sat V T V.mem env φ ↔
      Candidate.Sat V (V.app f T) V.mem (V.app f ∘ env) φ := by
  let s := push T env
  have m : ∀ n, V.mem (s n) A := by rintro (_|n); exact ta; exact ea n
  have sub : V.sub (s 0) H := h _ (c.hull.inside _ ta)
  have u := c.hull.agreement _ l s m
  unfold fenced at u
  rw [clip_small c s 0 m,clip_full s 0 sub,Decode.restrict_sat,Decode.restrict_sat] at u
  exact u.symm

theorem trans_part (c : Fragment.Collapse V H A U f l₀)
    (ta : V.mem T A) (h : V.isTrans T) : V.isTrans (V.app f T) := by
  intro x m y k
  obtain ⟨z,a,b,rfl⟩ := (c.graph.image ta).mp m
  obtain ⟨w,u,v,rfl⟩ := (c.graph.image a).mp k
  exact (c.reflects u ta).mpr (h _ b _ v)

theorem reflect_up {P₀ : Env V → Prop} (w : Certificate.Up V P₀) (B : V.obj) :
    ∃ φ T, ∀ {H A U f l₀}, Fragment.Collapse V H A U f l₀ → V.isTrans H →
      V.mem T A → φ ∈ l₀ → ∀ s, Certificate.Inside V A s → Certificate.Inside V B s →
        P₀ s → P₀ (V.app f ∘ s) := by
  obtain ⟨φ,e,up⟩ := w
  obtain ⟨T,j,t,r,q⟩ := Candidate.Down.universe_set V φ B
  refine ⟨fenced φ,T,?_⟩
  intro H A U f l₀ c h m l s i b y
  have k (n) := j _ (b n)
  apply up _ (trans_part c m t) _ (fun n => (c.reflects (i n) m).mpr (k n))
  exact (relativize c h m i l).mp ((Candidate.Down.absolute r φ q s k).mpr ((e s).mpr y))

end IU13B1.Prior
