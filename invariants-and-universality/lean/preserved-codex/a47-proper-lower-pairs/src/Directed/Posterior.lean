import Directed.ConflictNull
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}
variable {R : N M → N M → Real M → Prop} {P₀ : N M → Prop} {Q₀ : N M → N M → Prop}

variable {G₀ : Real M → Real M} {g₀ : Fn M} {U₀ : N M → N M → Real M → Prop}

/-- Two observations need induce the same fibers only inside D.
The approximating tables need not be nested or share any levels. -/
theorem incompatible (ad : AD M) (a : MapD F) (b : MapD G₀)
    (d : Region M D) (h : RowsAt F D f R) (g : RowsAt G₀ D g₀ U₀)
    (v : ∀ x y, D x → D y → (F x = F y ↔ G₀ x = G₀ y))
    (u : Region M E) (r : ∀ j, Local (f j) E) (w : ∀ j, Local (g₀ j) E)
    (k : β < α+γ) :
    AE (fun x => ¬(D x ∧ Often (supports f R E α β) (F x) ∧
      Often (supports g₀ U₀ (fun x => ¬E x) γ β) (G₀ x))) := by
  let S₀ := fun x => D x ∧ Often (supports f R E α β) (F x) ∧
    Often (supports g₀ U₀ (fun x => ¬E x) γ β) (G₀ x)
  have z : Region M (fun x => ¬E x) := fun x => (u x).neg
  have s : Region M S₀ := fun x =>
    (d x).and ((oftenD (supportsD h u _ _) (a x)).and (oftenD (supportsD g z _ _) (b x)))
  have p : Observable F D S₀ := by
    rintro x y l t c ⟨_,y₁,y₂⟩
    refine ⟨t,c ▸ y₁,?_⟩
    rwa [←(v x y l t).mp c]
  have q : Observable G₀ D S₀ := fun _ _ l t c => p _ _ l t ((v _ _ l t).mpr c)
  exact conflict_null u (often_price ad a d h u r s p (fun _ e => ⟨e.1,e.2.1⟩))
    (often_price ad b d g z (fun j => (w j).neg) s q (fun _ e => ⟨e.1,e.2.2⟩)) k

theorem no_oscillation (ad : AD M) (a : MapD F) (d : Region M D)
    (h : RowsAt F D f R) (u : Region M E) (r : ∀ j, Local (f j) E)
    (k : β < α+γ) :
    AE (fun x => D x → Often (supports f R E α β) (F x) →
      ∃ n, ∀ j, n ≤ j → ¬supports f R (fun x => ¬E x) γ β j (Cyl (F x) j)) := by
  apply (incompatible ad a a d h h (fun _ _ _ _ => Iff.rfl) u r r k).mono
  intro x t b c
  obtain ⟨n,v⟩ := not_forall.mp (fun s => t ⟨b,c,s⟩ :
    ¬ Often (supports f R (fun x => ¬E x) γ β) (F x))
  exact ⟨n,fun j r e => v ⟨j,r,e⟩⟩

end Predictor

end Directed
