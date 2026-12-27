import IU885Lebesgue

/-! InvariantChoice.tex, inv:t:q, lines 1274–1318 of the pinned manuscript.
All graph, event, real, and ultrafilter variables range over the original M.
Below uses the internal cone quantifier, and BelowBorel adds a total
Borel map of the representatives respecting the actual projections. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000


theorem printed_internal_8_8_5 (M : Type u) [lang.Structure M] [ZF M] (ad : AD M) :
    ∃ D d Q p μ R L H : M, Degrees D ∧ DegreeMap D d ∧ Classes Q ∧ QuotientProjection Q p ∧
      Scope μ Q p ∧ FairImage Q p μ R ∧ RepresentativeLaw Q p R μ ∧
      FairImage D d μ L ∧ Lebesgue D μ L ∧ Ultra D L ∧
      Projects p d H ∧ ImageOf Q R D L H ∧ Liftable p d H ∧
      (∀ W, Ultra Q W → Nonprincipal Q W → Below D Q W →
        ∃ ρ, RepresentativeLaw Q p W ρ ∧ Extracts Q p W R ρ μ) ∧
      ((∃ W, Ultra Q W ∧ Nonprincipal Q W ∧ Below D Q W) ↔ Below D Q R) ∧
      (Below D Q R → Below D D L) ∧
      ((∃ W, Ultra Q W ∧ Nonprincipal Q W ∧ BelowBorel D d Q p W) ↔ BelowBorel D d Q p R) ∧
      (BelowBorel D d Q p R → BelowBorel D d D d L) ∧
      Ultra Q R ∧ Nonprincipal Q R ∧
      ∀ V F, Ultra Q V → Nonprincipal Q V → PushOn Q R V F →
        ∃ ρ, RepresentativeLaw Q p V ρ ∧ Extracts Q p V R ρ μ := by
  obtain ⟨D,Q,p,R,μ,c,f,a,b,j,s,g,v,r,u,m⟩ := same_model M ad
  obtain ⟨d,t⟩ := degree_map a
  obtain ⟨L,H,k,y,h,i,l⟩ := degree_law j t v s g ad
  refine ⟨D,d,Q,p,μ,R,L,H,a,t,b,j,s,v,r,k,lebesgue t s k,y,i,h,l,?_,
    ⟨?_,fun x => ⟨R,m.1,m.2.1,x⟩⟩,fun x => x.image h,
    ⟨?_,fun x => ⟨R,m.1,m.2.1,x⟩⟩,fun x => x.image j.1 h l,m⟩
  · rintro W w n ⟨F,e,z⟩
    exact u _ _ e w n z
  · rintro ⟨W,w,n,F,e,z⟩
    obtain ⟨_,_,K,_,k',_⟩ := u _ _ e w n z
    exact Below.image (H:=K) ⟨F,e,z⟩ k'
  rintro ⟨W,w,n,F,e,z,x⟩
  obtain ⟨_,_,K,G,k',b',_,g',_⟩ := u _ _ e w n z
  exact BelowBorel.image (H:=K) ⟨F,e,z,x⟩ j.1 k' ⟨G,g',b'⟩
