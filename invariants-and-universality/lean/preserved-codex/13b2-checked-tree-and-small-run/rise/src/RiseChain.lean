import RiseFinite
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open Cross
variable {I J₀ α₀ β₀ : V.obj}

/-- Internal omega sequences of whole conditions and stabilization coordinates. -/
structure Chain (V : ZFCModel.{0}) (P L f g : V.obj) : Prop where
  times : V.Map f V.omega V.omegaTwo
  rows : V.Map g V.omega P
  nested : ∀ i j, V.mem i V.omega → V.mem j V.omega → V.sub i j →
    V.sub (V.app f i) (V.app f j)
  desc : ∀ i j, V.mem i V.omega → V.mem j V.omega → V.sub i j →
    V.atPair L (V.app g j) (V.app g i)
  fixed : ∀ i j, V.mem i V.omega → V.mem j V.omega → V.sub i j →
    ∀ x v, V.mem x (V.app f i) → (V.atPair (V.app g i) x v ↔ V.atPair (V.app g j) x v)
  covers : ∀ i x, V.mem i V.omega → support V (V.app g i) x →
    ∃ j, V.mem j V.omega ∧ V.mem x (V.app f j)

def Threaded (V : ZFCModel.{0}) (f g q : V.obj) :=
  ∀ t, V.mem t q ↔ ∃ i x v, V.mem i V.omega ∧ V.mem x (V.app f i) ∧
    V.atPair (V.app g i) x v ∧ t = V.ordered x v

theorem threads (c : Chain V P L f g) : ∃ q, Threaded V f g q := by
  obtain ⟨q,h⟩ := V.cut (V.sUnion P) (push f (push g (V.env V.omega)))
    (fun s => ∃ i x v a p, V.mem i (s 3) ∧ V.atPair (s 1) i a ∧ V.atPair (s 2) i p ∧
      V.mem x a ∧ V.atPair p x v ∧ s 0 = V.ordered x v) (by int16410)
  refine ⟨q,?_⟩
  intro t
  rw [h]
  constructor
  · rintro ⟨_,i,x,v,a,p,m,e,j,u,k,rfl⟩
    exact ⟨_,_,_,m,by rwa [map_at c.times e],by rwa [map_at c.rows j],rfl⟩
  rintro ⟨i,x,v,m,j,k,rfl⟩
  exact ⟨(V.laws.union_spec _ _).mpr ⟨_,(c.rows.2 i m).1,k⟩,
    i,x,v,_,_,m,(c.times.2 i m).2,(c.rows.2 i m).2,j,k,rfl⟩

theorem thread_at (h : Threaded V f g q) :
    V.atPair q x v ↔ ∃ i, V.mem i V.omega ∧ V.mem x (V.app f i) ∧ V.atPair (V.app g i) x v := by
  constructor
  · intro e
    obtain ⟨i,_,_,m,l,u,t⟩ := (h _).mp e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t
    exact ⟨_,m,l,u⟩
  rintro ⟨i,m,l,u⟩
  exact (h _).mpr ⟨i,_,_,m,l,u,rfl⟩

theorem compare_indices (i₀ : V.mem i V.omega) (j₀ : V.mem j V.omega) :
    V.sub i j ∨ V.sub j i := by
  rcases V.omega_ord.2.2 _ _ i₀ j₀ with rfl|u|v
  · exact .inl (refl _)
  · exact .inl (V.omega_ord.2.1 _ j₀ _ u)
  exact .inr (V.omega_ord.2.1 _ i₀ _ v)

theorem stable (c : Chain V P L f g) (h : Threaded V f g q)
    (m : V.mem i V.omega) (l : V.mem x (V.app f i)) : V.atPair q x v ↔ V.atPair (V.app g i) x v := by
  refine ⟨?_,fun t => (thread_at h).mpr ⟨_,m,l,t⟩⟩
  intro r
  obtain ⟨j,b,z,t⟩ := (thread_at h).mp r
  rcases compare_indices m b with u|u
  · exact (c.fixed _ _ m b u _ _ l).mpr t
  exact (c.fixed _ _ b m u _ _ z).mp t

end IU13B2.Dyadic.InternalTree.Rise
