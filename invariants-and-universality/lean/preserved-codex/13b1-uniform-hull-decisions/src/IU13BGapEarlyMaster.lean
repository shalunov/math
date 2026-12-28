import IU13BGapCovered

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


variable (sys : System V P L T D φ ψ) (ct : Cut V P t J)
    (ht : V.mem t V.omegaTwo) (lim : NoLast V t)


include sys ct ht lim in
theorem early_master (rd : Rise.Ready V P L A) (it : V.mem i t) (ia : V.mem i A)
    (ci : Cut V P i Q) (nb : Reading.Master V Q L A b)
    (request : Front V P Q L A i b F) :
    ∃ q, Reading.Master V J L A q ∧ Bank13B2.Prefix V q i b ∧ Tracks V J L t q F ∧
      Timely V J L A q t := by
  have o := ord_mem V.laws.omegaTwo_spec.1.1 ht
  have sub := V.laws.omegaTwo_spec.1.1.1 _ ht
  have reach : Rise.Span V P L A t :=
    fun x y xv xa yv ya => spanning sys rd x y (sub x xv) xa (sub y yv) ya
  obtain ⟨_,mp,dom,cl,_,_,_,ls,ret,w,w₀,w₁⟩ := id rd
  obtain ⟨B,f,g,h,tr,gu,i₀,b₀,F₀⟩ := Rise.guarded sys.iter o sub reach ret mp w₀
    (show Tile V P L A t i b F from ⟨it,ia,Q,ci,nb,request⟩)
  obtain ⟨q,mq,th,paths⟩ := join_route sys.iter o ct tr
  have u (k) (l : V.mem k V.omega) := (paths k l).1
  refine ⟨q,occupy sys o sub (.inl ht) cl lim w₁ dom tr gu ct ls mq th u,?_,?_,
    covered sys ct ht lim rd w₁ tr gu mq th u⟩
  · rw [←i₀,←b₀]; exact u _ V.laws.infinity.1.1
  rw [←F₀]
  exact Rise.preserve sys o sub cl lim w₁ dom tr gu ct th V.laws.infinity.1.1

end IU13B1.Gap
