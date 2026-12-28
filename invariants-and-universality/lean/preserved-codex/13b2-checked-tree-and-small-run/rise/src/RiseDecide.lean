import RiseColumn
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

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

theorem decide_index (V : ZFCModel.{0}) (P L X U : V.obj) (o : OrderOn V P L) :
    ∃ S, Count V S ∧ ∀ i, V.mem i V.omega →
      ∃ D, V.mem D S ∧ DenseOn V P L D ∧
        ∀ p, V.mem p D → (∃ x, V.mem x X ∧ HasValue V P L U x i p) ∨
          ∀ r, V.mem r P → V.atPair L r p → ∀ x, V.mem x X → ¬HasValue V P L U x i r := by
  obtain ⟨T,b⟩ := V.relate V.omega P (push X (V.env U))
    (fun e => ∃ x t, V.mem x (e 2) ∧ t = V.ordered x (e 0) ∧ V.atPair (e 3) t (e 1)) (by int16410)
  obtain ⟨f,g,S,l⟩ := schedule V P L T
  refine ⟨S,l.2.2.1,?_⟩
  intro i m
  obtain ⟨a,d⟩ := l.2.2.2 _ m
  have eq (q) : V.mem q (V.app f i) ↔ ∃ x, V.mem x X ∧ HasValue V P L U x i q := by
    rw [a]
    constructor
    · rintro ⟨j,r,k,h,e⟩
      obtain ⟨x,t,u,w,y⟩ := (b.2 _ _ m k).mp h
      exact ⟨_,u,t,w,j,r,k,y,e⟩
    rintro ⟨x,u,t,w,j,r,k,y,e⟩
    exact ⟨j,r,k,(b.2 _ _ m k).mpr ⟨x,t,u,w,y⟩,e⟩
  refine ⟨_,(l.2.1.2 _ m).1,Reading.dense o d,?_⟩
  intro p h
  rcases ((d _).mp h).2 with z|z
  · exact .inl ((eq _).mp z)
  exact .inr (fun _ j e _ x h => z _ j e ((eq _).mpr ⟨_,x,h⟩))

theorem ground_index (M : Presentation O) (g : Generic O G)
    (d : ∀ i, V.mem i V.omega →
      ∃ D, V.mem D S ∧ DenseOn V M.carrier M.edges D ∧
        ∀ p, V.mem p D → (∃ x, V.mem x X ∧ HasValue V M.carrier M.edges U x i p) ∨
          ∀ r, V.mem r M.carrier → V.atPair M.edges r p →
            ∀ x, V.mem x X → ¬HasValue V M.carrier M.edges U x i r)
    (s : V.sub S A) (h : Hits V M.carrier M.edges A G)
    (l : V.mem i V.omega) (x₀ : V.mem x X) (a : p ∈ G)
    (v : HasValue V M.carrier M.edges U x i p) :
    ∃ q y, q ∈ G ∧ V.mem q A ∧ V.mem y X ∧ HasValue V M.carrier M.edges U y i q := by
  obtain ⟨D,k,b,e⟩ := d i l
  obtain ⟨q,u,j,w⟩ := h _ (s _ k) b
  rcases e _ w with ⟨y,y₀,r⟩|z
  · exact ⟨q,y,u,j,y₀,r⟩
  obtain ⟨_,rfl,_,t,t₀,f,y⟩ := v
  have r := to_meets M g
  obtain ⟨b',b₀,bp,bq⟩ := r.directed _ _ a u
  exact (z _ (r.inside _ b₀) bq x x₀
    ⟨_,rfl,r.inside _ b₀,t,t₀,f,(graph_order M).transitive _ _ _ (r.inside _ b₀)
      (r.inside _ a) t₀ bp y⟩).elim

end IU13B2.Dyadic.InternalTree.Rise
