import IU13BPrefixDenied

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
variable {φ₀ ψ₀ : Formula} {u₁ v₂ : V.obj}


theorem overlay (sys : System V P L T D φ ψ)
    (h : V.mem t V.omegaOne) (e : V.mem V.empty t)
    (ch : ChosenAt V φ P L T D E W f j d K p t q)
    (hr : V.mem r P) (er : early V r (V.succ V.empty)) :
    ∃ b, V.mem b P ∧ early V b t ∧ V.atPair L b r ∧
      ∀ i w, i ≠ V.empty → V.atPair q i w → V.atPair b i w := by
  obtain ⟨s,z⟩ := V.cut q (V.env V.empty) (fun a =>
    ∃ i w, a 0 = V.ordered i w ∧ i ≠ a 1) (by int16410)
  change ∀ x, V.mem x s ↔ V.mem x q ∧ ∃ i w, x = V.ordered i w ∧ i ≠ V.empty at z
  let b := V.sUnion (V.pair r s)
  have y := union_iff V r s
  have left (i w) (a : V.atPair r i w) : i = V.empty :=
    ((V.mem_succ _ _).mp (er _ ⟨_,a⟩)).resolve_left (V.laws.empty_spec _)
  have decide' (i w) (a : V.atPair b i w) :
      V.atPair r i w ∨ (V.atPair q i w ∧ i ≠ V.empty) := by
    rcases (y _).mp a with ar|az
    · exact .inl ar
    obtain ⟨l,x,u,u',g⟩ := (z _).mp az
    exact .inr ⟨l, (ordered_inj (M := V) u').1 ▸ g⟩
  have r₀ := (sys.iter.conditions _).mp hr
  have q₀ := ch.legal sys h
  have eq := ((sys.iter.conditions _).mp q₀.1).1.2.1
  have sm := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ h
  have early' : early V b t := by
    rintro i ⟨u,a⟩
    rcases decide' _ _ a with ar|aq
    · exact (left _ _ ar).symm ▸ e
    exact q₀.2 _ ⟨_,aq.1⟩
  have ok : graphCS V b := by
    refine ⟨?_,?_,t,V.laws.omegaTwo_spec.1.1.1 _ sm,below_one h,early'⟩
    · intro u hu
      rcases (y _).mp hu with ar|az
      · exact r₀.1.1 _ ar
      obtain ⟨_,i,w,hu',_⟩ := (z _).mp az
      exact ⟨_,_,hu'⟩
    intro i v w a l
    rcases decide' _ _ a with ar|aq <;> rcases decide' _ _ l with br|bq
    · exact r₀.1.2.1 _ _ _ ar br
    · exact (bq.2 (left _ _ ar)).elim
    · exact (aq.2 (left _ _ br)).elim
    · exact eq _ _ _ aq.1 bq.1
  have hb : V.mem b P := by
    apply from_blank sys.iter ok
    intro i v a
    rcases decide' _ _ a with ar|aq
    · obtain rfl := left _ _ ar
      obtain ⟨x,_,g,rfl,u⟩ := r₀.2 _ _ ar
      have xe : x = V.empty := V.laws.ext _ _ (fun l => by
        constructor
        · intro m
          obtain ⟨_,_,_,_,a'⟩ := (g _).mp m
          exact (V.laws.empty_spec _ a').elim
        exact fun m => (V.laws.empty_spec _ m).elim)
      exact xe ▸ u
    obtain ⟨_,_,_,_,_,_,_,u⟩ := ch.support aq.1
    exact u.row sys
  refine ⟨b,hb,early',(sys.iter.order _ _ hb hr).mpr (fun i w m =>
    ⟨w,(y _).mpr (.inl m),.inl rfl⟩),?_⟩
  exact fun _ _ ne m => (y _).mpr (.inr ((z _).mpr ⟨m,_,_,rfl,ne⟩))

end IU13B1.Causal
