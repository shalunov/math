import IU13BGapWindow

namespace IU13B1.Gap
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


variable {h : V.obj} {yes : Bool}
variable (sys : System V P L T D φ ψ) (ct : Cut V P t J)
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}

theorem short_windows [Countable V.obj] (ht : V.mem t V.omegaOne)
    (pull : Lifts V (Cross.graph (cut_order sys.iter.orderOn ct)).carrier
      (Cross.graph (cut_order sys.iter.orderOn ct)).edges A)
    (m : Reading.Master V (Cross.graph (cut_order sys.iter.orderOn ct)).carrier
      (Cross.graph (cut_order sys.iter.orderOn ct)).edges A p) :
    ∀ i, V.mem i t → Window (cut_order sys.iter.orderOn ct) A p i := by
  let ordr := cut_order sys.iter.orderOn ct
  let N := Cross.graph ordr
  have a := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ ht
  have ot := ord_mem V.laws.omegaTwo_spec.1.1 a
  intro i it
  have b := V.laws.omegaTwo_spec.1.1.1 _ a _ it
  exact window _ (cut_projection sys.iter ot ct) b (at_cut sys.iter ot ct (ot.1 _ it) b)
    (lifts_raw ordr N pull) ((master_graph ordr N).mp m)

variable (src : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (trn : Translation M (Cross.graph (cut_order sys.iter.orderOn ct)) d A U f b π v W j K β μ R S D' T' σ)

include src trn in
theorem choose_short [Countable V.obj] (hp : V.mem p' J)
    (ph : Pairing V h) (hx : real V x) (rj : Rejects (Cross.graph (cut_order sys.iter.orderOn ct)) h x p' σ yes) :
    let N := Cross.graph (cut_order sys.iter.orderOn ct)
    ∃ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ u,
      Next N A U W D' t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ ∧
      Rise.Ready V P L A₁ ∧ V.mem S A₁ ∧ V.mem T' A₁ ∧ V.mem p' A₁ ∧
      Contrary N h x p' T' yes U₁ f₁ ∧
      Refines (internalOrder (cut_order sys.iter.orderOn ct)) u p' ∧
      Reading.Master V N.carrier N.edges A₁ u ∧
      ∀ i, V.mem i t → Window (cut_order sys.iter.orderOn ct) A₁ u i := by
  intro N
  obtain ⟨ls,args,vc⟩ := veto N hx ph trn.realName.word rj
  obtain ⟨rules,lh⟩ := lift_forms
  let params := p' :: S :: T' :: args
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,nxt,rd,_,inc⟩ :=
    Hulls.second src sys ct trn.realName.size σ (rules ++ ls) params
  obtain ⟨_,_,high⟩ := nxt.high
  have c := nxt.data.collapse
  have lp := lh high c.hull (fun p m => List.mem_append_left _ m) nxt.data.old nxt.data.edges
  have mp := inc p' (by simp [params])
  have mt := inc T' (by simp [params])
  have decision := vc c high.transitive (fun _ m => List.mem_append_right _ m)
    (fun _ k => inc _ (by simp [params,k])) nxt.data.old nxt.data.edges mp mt
  obtain ⟨u,d⟩ := nxt.serve p' ((N.valid _).mpr hp) mp
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,u,nxt,rd,inc _ (by simp [params]),mt,mp,decision,
    d.2.1,d.1,short_windows sys ct src.spine.short lp d.1⟩

end IU13B1.Gap
