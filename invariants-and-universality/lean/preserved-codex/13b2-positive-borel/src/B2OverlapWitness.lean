import B2OverlapJoin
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}

theorem commonRun.realize (r : commonRun V P J f) (d : overlapGraph V γ T U P J) :
    ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧
      ordinalProjection V γ T x y ∧ ordinalProjection V γ U x y := by
  obtain ⟨A,B,F,G,m,n,h,k,p⟩ := r.read d
  have t (i) (z : V.mem i V.omega) := r.fields d z (p _ z) (p _ (V.laws.infinity.1.2 _ z))
  obtain ⟨x,a,u⟩ := read_real_rows m (fun i z => (t i z).2.2.2.2.1)
  obtain ⟨y,b,v⟩ := read_real_rows n (fun i z => (t i z).2.2.2.2.2.1)
  obtain ⟨S,c,w⟩ := read_ordinal_rows h (fun i z => (t i z).2.2.1)
    (fun i z => (t i z).2.2.2.2.2.2.1)
  obtain ⟨Y,l,e⟩ := read_ordinal_rows k (fun i z => (t i z).2.2.2.1)
    (fun i z => (t i z).2.2.2.2.2.2.2)
  exact ⟨x,y,a,b,⟨S,c,fun i z => ⟨_,(t i z).2.2.1,w i z,
    _,_,_,_,_,u i z,v i z,rfl,rfl,rfl,(r.cells d z (p i z)).1⟩⟩,
    ⟨Y,l,fun i z => ⟨_,(t i z).2.2.2.1,e i z,
    _,_,_,_,_,u i z,v i z,rfl,rfl,rfl,(r.cells d z (p i z)).2⟩⟩⟩

/-- Disjointness of the two original projections persists on all real
    pairs of the receiving model, even those absent from the ground. -/
theorem projection_disjoint (ι : Inclusion V N₀)
    (h : ∀ x y, V.mem x (C V) → V.mem y (C V) →
      ordinalProjection V γ T x y → ¬ordinalProjection V γ U x y)
    {x y : N₀.obj} (t : ordinalProjection N₀ (ι.j γ) (ι.j T) x y) :
    ¬ordinalProjection N₀ (ι.j γ) (ι.j U) x y := by
  intro u
  obtain ⟨_,_,d⟩ := overlapGraph.build V γ T U
  obtain ⟨_,r⟩ := d.restore ι t u
  obtain ⟨_,_,a,b,c,e⟩ := r.realize d
  exact h _ _ a b c e

end IU13B2.Dyadic.InternalTree.Loom
