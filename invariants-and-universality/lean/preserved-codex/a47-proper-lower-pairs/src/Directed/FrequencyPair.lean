import Directed.FrequencyBand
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

theorem compatible_self (s : Compatible f R X f R X E β)
    (a : Often (supports f R E α β) X) : α ≤ β := by
  apply (total _ _).resolve_right
  intro t
  have y : β < α+0 := by change β < plus α 0; rwa [p0]
  exact s _ _ y a (usually_zero _ _ _ _ _)

def CommonBand (f : Fn M) (R : N M → N M → Real M → Prop) (X : Real M)
    (g : Fn M) (U₀ : N M → N M → Real M → Prop) (Y : Real M) (E : Real M → Prop)
    (β : N M) :=
  ∃ α n, α ≤ β ∧ ∀ j, n ≤ j →
    Band (R j (Cyl X j)) E α β (f j) ∧ Band (U₀ j (Cyl Y j)) E α β (g j)

theorem common_band (h : RowsAt F D f R) (g : RowsAt G₀ D g₀ U₀)
    (u : Region M E) (r : ∀ j, Local (f j) E) (w : ∀ j, Local (g₀ j) E)
    (xx : Compatible f R X f R X E β) (xy : Compatible f R X g₀ U₀ Y E β)
    (yx : Compatible g₀ U₀ Y f R X E β) (yy : Compatible g₀ U₀ Y g₀ U₀ Y E β) :
    CommonBand f R X g₀ U₀ Y E β := by
  let C := fun a => Often (supports f R E a β) X ∨ Often (supports g₀ U₀ E a β) Y
  have p : LocalPred M C := fun i =>
    (frequentD h u i (Num.const _) (RV.const _)).or
      (frequentD g u i (Num.const _) (RV.const _))
  have a (i) (l : C i) : i ≤ β := l.elim (compatible_self xx) (compatible_self yy)
  obtain ⟨α,t,z⟩ := max_index p (.inl (usually_zero _ _ _ _ _))
    ⟨S β,fun i l => ltS.mpr (a i l)⟩
  obtain ⟨γ,v⟩ := apart (ll (a α t) (le_of_lt (next β)))
  have o : β < α + γ := by change β < plus α γ;rw [←v];exact next _
  have b : α + γ = β + 1 := by change plus _ _ = plus _ _;rw [plus_one,v]
  have e := (not_or.mp z)
  obtain ⟨n,q⟩ := band_of_not_often h u r b e.1 (t.elim (xx _ _ o) (yx _ _ o))
  obtain ⟨m,s⟩ := band_of_not_often g u w b e.2 (t.elim (xy _ _ o) (yy _ _ o))
  exact ⟨α,plus n m,a α t,fun j l => ⟨q _ (ll (leP _ _) l),s _ (ll (leQ _ _) l)⟩⟩

theorem frequency_pair (ad : AD M) (a : MapD F) (b : MapD G₀)
    (d : Region M D) (h : RowsAt F D f R) (g : RowsAt G₀ D g₀ U₀)
    (v : ∀ x y, D x → D y → (F x = F y ↔ G₀ x = G₀ y))
    (u : Region M E) (r : ∀ j, Local (f j) E) (w : ∀ j, Local (g₀ j) E) (β : N M) :
    AE (fun x => D x → CommonBand f R (F x) g₀ U₀ (G₀ x) E β) := by
  have xx := compatible ad a a d h h (fun _ _ _ _ => Iff.rfl) u r r β
  have xy := compatible ad a b d h g v u r w β
  have yx := compatible ad b a d g h (fun x y l t => (v x y l t).symm) u w r β
  have yy := compatible ad b b d g g (fun _ _ _ _ => Iff.rfl) u w w β
  apply ((xx.both xy).both (yx.both yy)).mono
  rintro x ⟨⟨s,t⟩,p,q⟩ l
  exact common_band h g u r w (s l) (t l) (p l) (q l)

end Predictor

end Directed
