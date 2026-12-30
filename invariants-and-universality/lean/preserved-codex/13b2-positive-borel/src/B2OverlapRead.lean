import B2OverlapFields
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

theorem commonRun.read (r : commonRun V P J f) (d : overlapGraph V γ T U P J) :
    ∃ A B F G, V.Map A V.omega (C V) ∧ V.Map B V.omega (C V) ∧
      V.Map F V.omega (entryBank V T) ∧ V.Map G V.omega (entryBank V U) ∧
      ∀ n, V.mem n V.omega →
        pairedLevel V n (V.app A n) (V.app B n) (V.app F n) (V.app G n) (V.app f n) := by
  obtain ⟨_,r0⟩ := V.relate V.omega (C V) (V.env f)
    (fun s => ∃ p b u v, V.atPair (s 2) (s 0) p ∧
      pairedLevel V (s 0) (s 1) b u v p)
    (by unfold pairedLevel; int16410)
  obtain ⟨A,m0,k0⟩ := select r0 (by
    intro n i
    obtain ⟨_,_,_,_,w⟩ := r.atLevel d i
    exact ⟨_,(r.bounds d i w).1,_,_,_,_,(r.1.1.2 _ i).2,w⟩)
  obtain ⟨_,r1⟩ := V.relate V.omega (C V) (V.env f)
    (fun s => ∃ p a u v, V.atPair (s 2) (s 0) p ∧
      pairedLevel V (s 0) a (s 1) u v p)
    (by unfold pairedLevel; int16410)
  obtain ⟨B,m1,k1⟩ := select r1 (by
    intro n i
    obtain ⟨_,_,_,_,w⟩ := r.atLevel d i
    exact ⟨_,(r.bounds d i w).2.1,_,_,_,_,(r.1.1.2 _ i).2,w⟩)
  obtain ⟨_,r2⟩ := V.relate V.omega (entryBank V T) (V.env f)
    (fun s => ∃ p a b v, V.atPair (s 2) (s 0) p ∧
      pairedLevel V (s 0) a b (s 1) v p)
    (by unfold pairedLevel; int16410)
  obtain ⟨F,m2,k2⟩ := select r2 (by
    intro n i
    obtain ⟨_,_,_,_,w⟩ := r.atLevel d i
    exact ⟨_,(r.bounds d i w).2.2.1,_,_,_,_,(r.1.1.2 _ i).2,w⟩)
  obtain ⟨_,r3⟩ := V.relate V.omega (entryBank V U) (V.env f)
    (fun s => ∃ p a b u, V.atPair (s 2) (s 0) p ∧
      pairedLevel V (s 0) a b u (s 1) p)
    (by unfold pairedLevel; int16410)
  obtain ⟨G,m3,k3⟩ := select r3 (by
    intro n i
    obtain ⟨_,_,_,_,w⟩ := r.atLevel d i
    exact ⟨_,(r.bounds d i w).2.2.2,_,_,_,_,(r.1.1.2 _ i).2,w⟩)
  refine ⟨A,B,F,G,m0,m1,m2,m3,?_⟩
  intro n i
  obtain ⟨_,_,_,_,j0,u0⟩ := k0 _ i
  obtain ⟨_,_,_,_,j1,u1⟩ := k1 _ i
  obtain ⟨_,_,_,_,j2,u2⟩ := k2 _ i
  obtain ⟨_,_,_,_,j3,u3⟩ := k3 _ i
  rw [←map_at r.1.1 j0] at u0
  rw [←map_at r.1.1 j1] at u1
  rw [←map_at r.1.1 j2] at u2
  rw [←map_at r.1.1 j3] at u3
  dsimp only [push] at u0 u1 u2 u3
  rw [←(u0.unique u1).2.2.1,←(u0.unique u2).2.2.2.1,←(u0.unique u3).2.2.2.2]
  exact u0

end IU13B2.Dyadic.InternalTree.Loom
