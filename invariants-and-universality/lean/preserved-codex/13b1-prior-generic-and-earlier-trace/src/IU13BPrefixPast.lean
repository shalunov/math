import IU13BPrefixStep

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


theorem history_up (h : History V P W f B i H) :
    History V' (e.j P) (e.j W) (e.j f) (e.j B) (e.j i) (e.j H) := by
  intro z
  rw [e.members]
  constructor
  · rintro ⟨t,y,rfl⟩
    obtain ⟨p,m,l,k,a⟩ := (h _).mp y
    exact ⟨_,(e.mem _ _).mpr m,(e.graph _ _ _).mpr l,(early_iff e).mpr k,
      (pass_iff e).mpr fun _ _ x r => (e.graph _ _ _).mpr (a _ _ x r)⟩
  rintro ⟨p,m,l,k,a⟩
  obtain ⟨u,t,r,rfl,rfl⟩ := Large.Emb.Eval.old_edge e l
  exact ⟨_,(h _).mpr ⟨_,(e.mem _ _).mp m,r,(early_iff e).mp k,
    fun _ _ x w => (e.graph _ _ _).mp ((pass_iff e).mp a _ _ x w)⟩,rfl⟩

theorem initial (V : ZFCModel.{0}) (F i : V.obj) : ∃ X, Initial V F i X := by
  exact V.cut F (V.env i) (fun y => early V (y 0) (y 1)) (by unfold early support; int16410)

theorem initial_up (h : Initial V F i X) :
    Initial V' (e.j F) (e.j i) (e.j X) := by
  intro z
  constructor
  · intro l
    obtain ⟨p,m,rfl⟩ := (e.members _ _).mp l
    obtain ⟨k,a⟩ := (h _).mp m
    exact ⟨(e.mem _ _).mpr k,(early_iff e).mpr a⟩
  rintro ⟨l,m⟩
  obtain ⟨p,k,rfl⟩ := (e.members _ _).mp l
  exact (e.mem _ _).mpr ((h _).mpr ⟨k,(early_iff e).mp m⟩)

theorem slot_up :
    Slot V' (e.j F) V'.omega (e.j k) (e.j H) (e.j v) ↔ Slot V F V.omega k H v := by
  obtain ⟨X,m⟩ := initial V F k
  rw [slot_value (initial_up e m),slot_value m,←e.succ]
  constructor
  · rintro ⟨p,u,h,q,z,l⟩
    obtain ⟨r,t,rfl⟩ := (e.members _ _).mp h
    obtain ⟨_,y,g,a,rfl⟩ := Large.Emb.Eval.old_edge e q
    obtain rfl := e.inj _ _ a
    rw [←interpret_lift e,←interpret_lift e] at l
    exact ⟨_,_,t,g,(early_iff e).mp z,(raw_step e).mp l⟩
  rintro ⟨p,u,h,q,z,l⟩
  refine ⟨_,_,(e.mem _ _).mpr h,(e.graph _ _ _).mpr q,(early_iff e).mpr z,?_⟩
  rw [←interpret_lift e,←interpret_lift e]
  exact (raw_step e).mpr l

end IU13B1.Causal
