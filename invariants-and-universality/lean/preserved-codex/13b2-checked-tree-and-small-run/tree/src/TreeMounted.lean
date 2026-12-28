import TreeRefresh
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension SyntaxAll
namespace Construction
variable {φ₀ ψ₀ : Formula} {Ω o h M T' D' A' : V.obj}

open Cross
structure Mounted (s : Cross.Stage V P L T D₀ Q R a) (N E X Y : V.obj) : Prop where
  written : LocalTables s.site a N E X Y
  exactSlice : Cross.Stage.Slice V Q a T D₀ X Y
  evaluated : ∀ {G : Set V.obj} (g : Generic (internalOrder s.it.orderOn) G)
    (A : Stock (s.world g)), ∃ W : Presentation (tripleOrder A),
      (s.before g).name N = W.carrier ∧ (s.before g).name E = W.edges ∧
      DyadicTables T D₀ a s.site (s.before g) A ∧
      (∀ p x, V.mem p R → Bank13B2.Prefix V p a x →
        (p ∈ segment V G R ↔ x ∈ segment V G Q ∧
          ∀ v, V.atPair p a v → (s.before g).name v ∈ s.active g A)) ∧
      ∃ z : Generic (tripleOrder A) (s.active g A),
        Generic (first (s.world g)) (firstFilter (s.world g) (s.active g A)) ∧
        Generic (successor A (factor_first z)) (secondFilter z) ∧
        joint A (factor_first z) (secondFilter z) = s.active g A

theorem mount (σ₀ : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
    (c : Cut V P a Q) (d : Cut V P (V.succ a) R) :
    ∃ (s : Cross.Stage V P L T D₀ Q R a) (N E X Y : V.obj), Mounted s N E X Y := by
  obtain ⟨N,E,k,j⟩ := Construction.refresh σ₀ ha c
  obtain ⟨X,Y,l,u⟩ := Cross.Stage.uniform_receiver σ₀.iter ha (next_coord ha) c d N E
  have slice := k _ _ l
  obtain ⟨s,t⟩ := u slice
  refine ⟨s,N,E,X,Y,l,slice,?_⟩
  intro G g A
  obtain ⟨W,b,e⟩ := j (s.before g) A
  obtain ⟨v,z,h,f⟩ := t g A W b e
  exact ⟨W,b,e,s.realize_slice g A slice (local_realized _ l (s.before g) A W b e),
    v,z,factor_first z,h,f⟩

theorem installed (V : ZFCModel.{0}) :
    ∃ P L T D φ ψ, System V P L T D φ ψ ∧
      ∀ a, V.mem a V.omegaTwo → ∃ Q R, Cut V P a Q ∧ Cut V P (V.succ a) R ∧
        ∃ (s : Cross.Stage V P L T D Q R a) (N E X Y : V.obj), Mounted s N E X Y := by
  obtain ⟨P,L,T,D,φ,ψ,r⟩ := system V
  refine ⟨P,L,T,D,φ,ψ,r,?_⟩
  intro a h
  obtain ⟨_,c⟩ := cut_exists V P a
  obtain ⟨_,d⟩ := cut_exists V P (V.succ a)
  exact ⟨_,_,c,d,mount r h c d⟩
end Construction

end IU13B2.Dyadic.InternalTree
