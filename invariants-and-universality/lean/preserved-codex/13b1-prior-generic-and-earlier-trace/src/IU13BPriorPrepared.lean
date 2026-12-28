import IU13BPriorRich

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


theorem simultaneous (sys : System V P L T D φ ψ) (M : Presentation Ω)
    (prop : Rich M) (hp : V.mem p M.carrier) (τ : V.obj)
    (i : V.mem a d) (o : V.Ordinal d) (ls : List Formula) (args : List V.obj) :
    ∃ H A U f b π s r v X Y Z₀ W t j q, Source M a d p τ H A U f b π s r v X Y Z₀ W t j ls ∧
      Rise.Ready V P L A ∧ (∀ x ∈ args, V.mem x A) ∧ Refines Ω q p ∧
      Reading.Master V M.carrier M.edges A q := by
  obtain ⟨Y,dy⟩ := Rise.supplies V P
  obtain ⟨R,u⟩ := Cross.digits M V.omega τ
  obtain ⟨_,_,_,s⟩ := Reading.schedule V M.carrier M.edges R
  obtain ⟨S,j,e⟩ := Bank13B2.count_union (V.refl_bound V.omega) s.2.2.1
  let args₀ := V.omegaTwo :: P :: Y :: M.carrier :: M.edges :: τ :: a :: d :: p :: args
  obtain ⟨k,χ,H,h,c,_⟩ := universe_above V (dataSet V S args₀)
  have sub := h.transitive _ c
  have ma (x) (m : x ∈ args₀) := sub _ ((data_iff args₀).mpr (.inr (.inr m)))
  have base := (tuples h).both ((full V H h.transitive).both ((extensional h).both (elementary h ls)))
  have guards := indexed_rules sys h (ma P (by simp [args₀])) (ma Y (by simp [args₀])) dy
  have checks := (Reading.tests h (ma M.carrier (by simp [args₀])) M.edges).both (prefixes h)
  have wo := ma V.omegaTwo (by simp [args₀])
  have domain := (domain_rule sys.iter h wo).both (adjacent_rules h wo)
  have mp := ma P (by simp [args₀])
  have dense := (lift_sets h mp L).both (retrieval h mp L)
  obtain ⟨_,m,k₀⟩ := (base.both (guards.both checks)).both (domain.both dense)
  obtain ⟨A,q,z,w,y,l,ref,master⟩ := prop _ hp _ _ _ V.omega
    (h.transitive _ (ma M.carrier (by simp [args₀]))) sub ((data_iff _).mpr (.inr (.inl rfl)))
    (data_count args₀ j) m
  obtain ⟨⟨⟨l₀,l₁,l₂,l₃⟩,guard,t₀,t₁⟩,⟨dom,a₀,a₁⟩,ca,cb⟩ := k₀ _ y l
  have hull : Hull V H A ls := ⟨y,z,w _ ((data_iff _).mpr (.inr (.inl rfl))),l₀,l₁,l₂,l₃⟩
  have inc (x) (m : x ∈ args₀) := w _ ((data_iff args₀).mpr (.inr (.inr m)))
  have all : V.sub S A := fun _ r => w _ ((data_iff _).mpr (.inl r))
  obtain ⟨B,U,F,gf⟩ := Fragment.graph V A
  have eq := gf.total
  subst B
  obtain ⟨b,b₀,b₁⟩ := hull.roster
  obtain ⟨_,_,_,_,y'⟩ := reader M u s (fun _ r => all _ ((e _).mpr (.inr r))) b₀ b₁
  obtain ⟨_,_,_,n⟩ := masks y'.grid b₀ M.carrier M.edges V.omega
  have ia := inc a (by simp [args₀])
  obtain ⟨W,t,j',sp⟩ := spine o i z ia
  exact ⟨H,A,U,F,b,_,_,_,_,_,_,_,W,t,j',q,
    ⟨⟨k,χ,h⟩,⟨⟨hull,gf⟩,inc _ (by simp [args₀]),inc _ (by simp [args₀]),
      inc _ (by simp [args₀]),fun _ r => all _ ((e _).mpr (.inl r)),t₀,t₁,y',n⟩,
      i,ia,inc _ (by simp [args₀]),inc _ (by simp [args₀]),sp⟩,
    ⟨hull.digits _ V.laws.infinity.1.1,inc _ (by simp [args₀]),dom l₁,a₀,a₁,t₁,
      guard ⟨z,hull.nat,l₀⟩,ca,cb l₀,b,b₀,b₁⟩,fun _ r => inc _ (by simp [args₀,r]),ref,master⟩

end IU13B1.Prior
