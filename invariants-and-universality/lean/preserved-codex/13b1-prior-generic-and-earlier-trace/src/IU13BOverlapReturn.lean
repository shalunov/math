import IU13BOverlapJoined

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


variable {A₀ : Stock V}
variable (w : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable {U₀ ρ₀ : V.obj}

variable {sys : System V P L T D φ ψ} {cut : Cut V P t J}
  (asmb : Assembly M A₀ sys Q R a d p τ U₀ ρ₀ H A U f b π s r v X Y Z₀ W t j J q μ
    R₁ S₁ D₁ K₁ σ l₀ cut)

def Recorded (M : Presentation Ω) (A₀ : Stock V) (U₀ ρ₀ f : V.obj) :=
    ∀ {Z F}, ∀ (z : Generic Ω Z) (y : Generic (tripleOrder A₀) F),
      Pull V U₀ ρ₀ F = Motion.View V U₀ Z → ∀ x y', real V x → real V y' →
      let h := factor_first y
      ((extension M z).atPair (z.name f) (check M z x) (check M z y') ↔
        (Ext h).atPair (IU13B2.Dyadic.F h) (ck h x) (ck h y'))

include asmb in
theorem Assembly.returned [Countable V.obj]
    {N' E' F' I' u' f' σ' C' f₀ : V.obj} (s₀ : Cross.Stage V P L T D Q R V.empty)
    (mount' : Mounted s₀ N' E' F' I')
    (graph₀ : Recorded M A₀ U₀ ρ₀ f₀)
    (graph' : BaseGraph (Cross.graph (cut_order sys.iter.orderOn cut)) Q R f')
    (rej : Reject (Cross.graph (cut_order sys.iter.orderOn cut)) C' f' u' q σ')
    (l₁ : List Formula) (params : List V.obj) :
    let B' := Cross.graph (cut_order sys.iter.orderOn cut)
    let O' := internalOrder (cut_order sys.iter.orderOn cut)
    ∃ x y q', Refines O' q' q ∧ Denial B' C' f' u' q' σ' x y ∧
    ∃ A₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁,
      V.sub A A₁ ∧ V.mem S₁ A₁ ∧ V.mem K₁ A₁ ∧ V.mem x A₁ ∧ V.mem y A₁ ∧
      V.mem q' A₁ ∧ (∀ x ∈ params, V.mem x A₁) ∧
      ∃ l z, Serves B' A₁ b₁ π₁ σ s₁ r₁ v₁ X₁ Y₁ q' l ∧ Refines Ω z p ∧
        ∀ {Z}, ∀ gen : Generic Ω Z, z ∈ Z →
          (extension M gen).atPair (gen.name f₀) (check M gen x) (check M gen y) ∧
          ∃ G, ∃ g : Generic O' G, l ∈ G ∧ q' ∈ G ∧
            Scans M B' Z g A A₁ b π v U₀ S₁ K₁ f₁ τ σ ∧
            ¬((extension B' g).atPair (g.name u') (g.name σ') (check B' g x) ↔ V.atPair C' x y) ∧
            ∀ u v, real V u → real V v →
              ((extension M gen).atPair (gen.name f₀) (check M gen u) (check M gen v) ↔
               (extension B' g).atPair (g.name f') (check B' g u) (check B' g v)) := by
  intro B' O'
  obtain ⟨x,y,hx,hy,q',le,no⟩ := rej
  obtain ⟨_,A₁,_,f₁,b₁,π₁,s₁,r₁,v₁,X₁,Y₁,_,_,s',i₀,i₁,ls,l,z,sv,lp,rst⟩ :=
    asmb.joined le l₁ (x :: y :: q' :: params)
  refine ⟨x,y,q',le,⟨hx,hy,no⟩,A₁,f₁,b₁,π₁,s₁,r₁,v₁,X₁,Y₁,s',i₀,i₁,
    ls _ (by simp),ls _ (by simp),ls _ (by simp),fun x n => ls _ (by simp [n]),l,z,sv,lp,?_⟩
  intro Z gen hz
  obtain ⟨_,y',e,G,g,r₀,r₁,st,scan⟩ := rst gen hz
  have eq (u v) (hu : real V u) (hv : real V v) :=
    (graph₀ gen y' e u v hu hv).trans ((origin_graph s₀ mount' y' st u v).trans
      (graph' g u v hu hv).symm)
  obtain ⟨at_xy,neg⟩ := no g r₁
  exact ⟨(eq _ _ hx hy).mpr at_xy,G,g,r₀,r₁,scan,neg,eq⟩

end IU13B1.Overlap
