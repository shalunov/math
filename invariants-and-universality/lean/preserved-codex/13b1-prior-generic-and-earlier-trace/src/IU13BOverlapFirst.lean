import IU13BOverlapJoin

namespace IU13B1.Overlap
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


variable (sys : System V P L T D φ ψ) (s₀ : Cross.Stage V P L T D Q R V.empty)
    (m₀ : Mounted s₀ X Y U H) (A₀ : Stock V)

variable {Rel : Set V.obj → Set V.obj → Prop}

include sys m₀ in
theorem first [Countable V.obj] (i : V.mem a d) (o : V.Ordinal d)
    (old : Opens Ω A₀ Rel p) (live : Insists Ω A₀ Rel p)
    (M : Presentation Ω) (τ : V.obj) (l₀ : List Formula) (params : List V.obj) :
    ∃ H' A U' f b π s r v X' Y' Z₀ W t j,
      Source M a d p τ H' A U' f b π s r v X' Y' Z₀ W t j l₀ ∧
      Rise.Ready V P L A ∧ (∀ x ∈ params, V.mem x A) ∧
      ∃ q, Reading.Master V R L A q ∧
        ∀ J, ∀ cut : Cut V P t J,
          let O' := internalOrder (cut_order sys.iter.orderOn cut)
          V.mem q J ∧ ∀ l, Refines O' l q → Joins Ω O' A₀ Rel Q R p l := by
  obtain ⟨c,hc,slot⟩ := old
  obtain ⟨r,u,hr,h₀,h₁⟩ := every_slot s₀ m₀ c hc
  obtain ⟨H',A,U',f,b,π,s,r',v,X',Y',Z₀,W,t,j,w,e,m,serve⟩ :=
    common sys M i o p τ l₀ (V.succ V.empty :: r :: params)
  obtain ⟨q,k,mt⟩ := serve _ R (m _ (by simp)) s₀.next s₀.right r hr (m _ (by simp))
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,e,fun x h => m x (by simp [h]),q,mt,?_⟩
  intro J cut O'
  have b' := V.laws.omegaTwo_spec
  have ht := b'.1.1.1 _ b'.2.1 _ w.spine.short
  have nt := w.spine.positive
  have ot := ord_mem b'.1.1 ht
  have sub : V.sub (V.succ V.empty) t := fun x h =>
    ((V.mem_succ _ _).mp h).elim (ot.1 _ nt _) (fun f' => f'.symm ▸ nt)
  refine ⟨cut_inside s₀.right cut sub q mt.1,?_⟩
  intro l hl
  apply transfer sys s₀ m₀ A₀ cut ht nt c slot live hl.1
  intro G F g h' started
  have z := ((meeting_iff _).mp g).weak _ _ h' ((s₀.right _).mp mt.1).1 hl.2.2
  have m' := ((meeting_iff _).mp g).weak _ _ z ((s₀.right _).mp hr).1 k
  exact h₁ ▸ (started _ hr).mp m' u h₀

end IU13B1.Overlap
