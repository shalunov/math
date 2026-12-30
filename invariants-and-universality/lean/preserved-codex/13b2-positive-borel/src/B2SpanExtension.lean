import B2SpanAgreement
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E C : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection

theorem captures.span {A D : (extension M g).obj} (c : captures M g A D B α β T)
    (h : graphSpan V B i κ χ d) (a : V.mem α i) (b : V.mem β i)
    (ψ : Formula) (read : ∀ x, insidePredicate (extension M g).mem
      (sharpMarkedGenericImage M g B) D ψ x ↔ sharpLiteralConstructible (extension M g) A x) :
    graphSpan (extension M g) A (check M g i) (check M g κ) (check M g χ) (check M g d) := by
  let ι := checkInclusion M g
  obtain ⟨p,pr⟩ := h.length
  refine ⟨sharp_checked_ordinal M g h.anchor,(ι.mem _ _).mpr h.above,
    sharp_checked_ordinal M g h.cap,(ι.mem _ _).mpr h.next,(rank_subset ι).mpr h.strip,
    ⟨_,pr.image ι⟩,?_⟩
  intro n w z r l q
  obtain ⟨m,t,rfl⟩ := (ι.members V.omega _).mp w
  obtain ⟨z',u,rfl⟩ := risingTuple.reflect ι t l
  obtain ⟨r',v,rfl⟩ := risingTuple.reflect ι t q
  exact c.span_agree h a b t u v ψ read

theorem graphSpans.preserve (s : graphSpans V) (M : Presentation O) (g : Generic O S) :
    graphSpans (extension M g) := by
  intro A γ o z d k od ok
  obtain ⟨δ,r,rfl⟩ := sharp_original_no_new_ordinals M g _ od
  obtain ⟨l,v,rfl⟩ := sharp_original_no_new_ordinals M g _ ok
  obtain ⟨L,B,α,β,T,Q,H,ob,bb,data,⟨ψ,read⟩,_⟩ := prepare_mark M g A γ o z
  obtain ⟨X,Y,f,u,τ,ρ,ξ,p⟩ := data.1.data
  obtain ⟨x,early,bound⟩ := p.early v
  obtain ⟨i,κ,χ,m,h⟩ := s B β ob bb δ x r early.1
  obtain ⟨a,b,_⟩ := early.2 i h.anchor m
  exact ⟨_,_,_,((checkInclusion M g).mem _ _).mpr (bound _ h.anchor m),
    data.1.span h a b ψ read⟩

end IU13B2.Dyadic.InternalTree.Loom
