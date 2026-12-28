import IU13BOverlapOpen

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

def Joins (Ω Ω' : IU11121.Forcing.Order V.toSets) (A₀ : Stock V)
    (Rel : Set V.obj → Set V.obj → Prop) (Q R p l : V.obj) :=
  ∃ r, Refines Ω r p ∧ ∀ {Z}, Generic Ω Z → r ∈ Z →
    ∃ F, Generic (tripleOrder A₀) F ∧ Rel Z F ∧ ∃ G,
      Generic Ω' G ∧ l ∈ G ∧ Starts V Q R G F

include sys m₀ in
theorem transfer [Countable V.obj] (cut : Cut V P t J) (ht : V.mem t V.omegaTwo)
    (nt : V.mem V.empty t) (c : V.obj)
    (slot : ∀ {F}, Generic (tripleOrder A₀) F → c ∈ F →
      ∃ Z, Generic Ω Z ∧ p ∈ Z ∧ Rel Z F)
    (force : Insists Ω A₀ Rel p) (hl : V.mem l J)
    (use : ∀ {G F}, Generic (internalOrder s₀.it.orderOn) G → l ∈ G →
      Starts V Q R G F → c ∈ F) :
    Joins Ω (internalOrder (cut_order sys.iter.orderOn cut)) A₀ Rel Q R p l := by
  obtain ⟨d,hd,all⟩ := short_cone sys s₀ m₀ A₀ ((cut _).mp hl).1
  obtain ⟨F,y,j⟩ := generate (tripleOrder A₀) (p := d) hd
  obtain ⟨G,u,m,k⟩ := all y j
  obtain ⟨Z,z,a',e⟩ := slot y (use u m k)
  obtain ⟨r,_,b',v'⟩ := force z a' y e d j
  refine ⟨r,b',?_⟩
  intro Z' g hr
  obtain ⟨F',y',t',e'⟩ := v' g hr
  obtain ⟨G',u',m',k'⟩ := all y' t'
  have o := ord_mem V.laws.omegaTwo_spec.1.1 ht
  have sub : V.sub (V.succ V.empty) t := fun x h =>
    ((V.mem_succ _ _).mp h).elim (o.1 _ nt _) (fun e₀ => e₀.symm ▸ nt)
  exact ⟨_,y',e',_,segment_generic sys.iter ht cut u',⟨m',hl⟩,
    fun x h => (and_iff_left (cut_inside s₀.right cut sub x h)).trans (k' x h)⟩

end IU13B1.Overlap
