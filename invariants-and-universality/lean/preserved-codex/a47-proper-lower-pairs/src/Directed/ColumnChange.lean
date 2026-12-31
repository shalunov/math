import Directed.LocalException
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900
open LeastPredecessor.Internal IU8114.Finite FirstJump.Minima.Internal _root_.Edge
variable {T₀ : N M → N M → Real M → Prop}
variable {ρ : Real M → Real M → Prop}
variable {φ ψ : Real M → Real M}

/-- A single program is used for all columns. -/
theorem change_columns (h : Scan X ψ) (d : Stages X T₀) :
    ∃ D, Stages X D ∧ ∀ j W, (∃ t, D j t W) ↔ ∃ t, T₀ j t (ψ W) := by
  obtain ⟨y,b,c,u⟩ := h
  let H j t W := ∃ z, z < t ∧ b z ≤ t ∧ T₀ j z (ψ W)
  have v : Stages X H := by
    constructor
    · rintro _ _ _ _ g ⟨z,l,q,s⟩
      exact ⟨z,l,q,d.localAt _ _ _ _ (u _ _ _ (g.mono q)) s⟩
    · rintro _ _ _ g _ ⟨z,l,q,s⟩
      exact ⟨z,tll l g,ll q g,s⟩
    unfold H
    apply checkSome _ ident.right.left
    exact (Check.le (c.ap ident.right) ident.left.right.left).both
      (digits_check d (y (Digits.word ident.left.right.right)) ident.left.left ident.right)
  refine ⟨H,v,fun _ _ => ?_⟩
  exact ⟨fun ⟨_,z,_,_,r⟩ => ⟨z,r⟩,
    fun ⟨z,r⟩ => ⟨plus (S z) (b z),z,tll (next _) (leP _ _),leQ _ _,r⟩⟩

theorem attach_columns (e : N M) (h : Scan X φ) (d : Stages X T₀) :
    ∃ D, Stages X D ∧ ∀ j V, lim (byIndex D j) V ↔
      ∃ Y, LeastPredecessor.Internal.Runs e (φ V) Y ∧ lim (byIndex T₀ j) (join V Y) := by
  obtain ⟨y,b,c,u⟩ := h
  have v : Stages X (_root_.Edge.attach e φ b T₀) := by
    constructor
    · rintro _ _ _ _ g ⟨w,l,p,a,z,r⟩
      exact ⟨w,l,p,a,z.localize (u _ _ _ (g.mono a)),d.localAt _ _ _ _
        (LeastPredecessor.Internal.weave (g.mono p) (same _ _)) r⟩
    · rintro _ _ _ g _ ⟨w,l,p,a,z,r⟩
      exact ⟨w,tll l g,ll p g,ll a g,z,r⟩
    unfold _root_.Edge.attach
    apply checkSome _ ident.right.left
    exact (Check.le ident.right.right.left ident.left.right.left).both
      ((Check.le (c.ap ident.right.left) ident.left.right.left).both
        ((writesPC e (y (Digits.word ident.left.right.right)) ident.right.left
          (ident.left.left.add ident.right.right.left) (Digits.word ident.right.right.right)).both
          (digits_check d ((Digits.word ident.left.right.right).weave (Digits.word ident.right.right.right))
            ident.left.left ident.right.right.left)))
  refine ⟨_,v,fun j V => ?_⟩
  constructor
  · intro s
    have q (i) : ∃ t Y, writes e (φ V) t (S i) Y := by
      obtain ⟨_,w,_,_,_,a,_⟩ := s (S i)
      exact ⟨_,_,fun _ l => a _ (tll l (ll (cpR _ _) (leP _ _)))⟩
    obtain ⟨Y,p⟩ := CohenInternal.runs_from_prefixes q
    refine ⟨Y,p,fun i => ?_⟩
    obtain ⟨_,w,_,_,_,a,g⟩ := s i
    exact ⟨_,d.localAt _ _ _ _ (LeastPredecessor.Internal.weave (same _ _)
      (flip ((a.unique p).mono (leQ _ _)))) g⟩
  rintro ⟨Y,p,s⟩ i
  obtain ⟨m,g⟩ := s i
  obtain ⟨t,a⟩ := LeastPredecessor.Internal.Runs.prefix p (plus (cp j i) m)
  let w := cp t (cp m (Cyl Y (plus (cp j i) m)))
  refine ⟨plus (S w) (plus m (b t)),w,tll (next _) (leP _ _),?_⟩
  have r := sample_agrees Y (plus (cp j i) m)
  simp only [w,lo_cp,hi_cp]
  exact ⟨ll (leP _ _) (leQ _ _),ll (leQ _ _) (leQ _ _),a.change r,
    d.localAt _ _ _ _ (LeastPredecessor.Internal.weave (same _ _) (r.mono (leQ _ _))) g⟩

end Game

end Observation

end Directed
