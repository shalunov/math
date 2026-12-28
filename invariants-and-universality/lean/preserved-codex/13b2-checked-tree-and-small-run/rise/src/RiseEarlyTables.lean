import RiseSplit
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

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

theorem pull_rows {I : V.obj} (t : atCut V Q I a W₀) {H' : Set V.obj}
    (h : Generic O (segment V H' Q)) (M : Presentation O) :
    let K := extension M h
    let j := checkInclusion M h
    ∃ Y, ∀ x, V.mem x a → ∀ i, V.mem i I → (K.atPair Y (j.j x) (j.j i) ↔
      readEarly V (fun p => p ∈ H' ∧ V.mem p Q) W₀ x i) := by
  intro K j
  obtain ⟨R,r⟩ := flatten t
  obtain ⟨Y,y⟩ := K.relate (j.j a) (j.j I) (push (j.j R) (K.env (filterObj M h)))
    (fun s => ∃ p u, K.mem p (s 3) ∧ u = K.ordered (s 0) (s 1) ∧ K.atPair (s 2) u p) (by int16410)
  refine ⟨Y,?_⟩
  intro x u i v
  apply (y.2 _ _ ((j.mem _ _).mpr u) ((j.mem _ _).mpr v)).trans
  constructor
  · rintro ⟨_,_,m,rfl,k⟩
    obtain ⟨p,b,rfl⟩ := (filter_mem M h _).mp m
    exact ⟨_,b,(r _ u _ v p b.2).mp ((j.graph _ _ _).mp (by rw [j.ordered]; exact k))⟩
  rintro ⟨p,b,s⟩
  exact ⟨_,_,(filter_mem M h _).mpr ⟨_,b,rfl⟩,j.ordered _ _,(j.graph _ _ _).mpr ((r _ u _ v p b.2).mpr s)⟩

def AgreesBelow {V E K : ZFCModel.{0}} (v : Inclusion V E) (u : Inclusion V K)
    (a I : V.obj) (Z : E.obj) :=
  ∃ Y, ∀ x, V.mem x a → ∀ i, V.mem i I →
    (K.atPair Y (u.j x) (u.j i) ↔ E.atPair Z (v.j x) (v.j i))

theorem common_bound (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {I : V.obj} (s : V.AtMost I V.omegaOne) (Z : (extension M g).obj) :
    ∃ b, V.Map b V.omegaTwo V.omegaTwo ∧ ∀ a Q, V.mem a V.omegaTwo → closedUnder V b a →
      ∀ (c : Cut V P a Q) (h : Generic (internalOrder (cut_order sys.iter.orderOn c)) (segment V G Q)),
        AgreesBelow (checkInclusion M g) (checkInclusion (Cross.graph (cut_order sys.iter.orderOn c)) h) a I Z := by
  obtain ⟨N,Y,m,r⟩ := banks sys M g I Z
  obtain ⟨_,_,b,l,t,y⟩ := reduce_all sys.iter.orderOn (chain_bound sys hc) sys.iter.supports s m
  refine ⟨b,t,?_⟩
  intro a Q a₀ z c h
  obtain ⟨W,w,u⟩ := cut_names l t y a₀ z c
  obtain ⟨A,d⟩ := pull_rows w h (Cross.graph (cut_order sys.iter.orderOn c))
  refine ⟨A,?_⟩
  intro x k i j
  have b := read_cut sys.iter.orderOn w (N := N) (fun x k => (u x k).2)
    ((meeting_iff _).mp g) _ k _ j
  exact (d _ k _ j).trans (b.symm.trans (r _ (V.laws.omegaTwo_spec.1.1.1 _ a₀ _ k) _ j))

end IU13B2.Dyadic.InternalTree.Rise
