import B2ReadLetters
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
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}

def combinedTrack (V : ZFCModel.{0}) (π t A D Y R Q : V.obj) :=
  ∀ z u, real V z → V.mem u Y → (V.atPair Q z u ↔
    ∃ b c, real V b ∧ V.mem c Y ∧ readLetters V A D u b c ∧
      avoidRow V π t z b ∧ V.atPair R b c)

theorem buildTrack (V : ZFCModel.{0}) (π t A D Y R : V.obj) :
    ∃ Q, combinedTrack V π t A D Y R Q := by
  obtain ⟨Q,r⟩ := V.relate (C V) Y
    (push (C V) (push Y (push A (push D (push π (push t (V.env R)))))))
    (fun s => ∃ b c, V.mem b (s 2) ∧ V.mem c (s 3) ∧ readLetters V (s 4) (s 5) (s 1) b c ∧
      avoidRow V (s 6) (s 7) (s 0) b ∧ V.atPair (s 8) b c)
    (by unfold readLetters avoidRow inRawTrack Address; int16410)
  exact ⟨Q,r.2⟩

theorem combinedTrack.projection (h : combinedTrack V π t₀ A D Y R Q)
    (b : Baire V Y) (d : letterBank V V.omega V.omega A D) (p : real V z) :
    (∃ u, V.mem u Y ∧ V.atPair Q z u) ↔
      ∃ r c, real V r ∧ V.mem c Y ∧ avoidRow V π t₀ z r ∧ V.atPair R r c := by
  constructor
  · rintro ⟨u,m,j⟩
    obtain ⟨_,_,l,s,_,w⟩ := (h _ _ p m).mp j
    exact ⟨_,_,l,s,w⟩
  rintro ⟨r,c,l,s,w⟩
  obtain ⟨u,m,j⟩ := d.encode ((b _).mp s) r
  have k := (b _).mpr m
  exact ⟨u,k,(h _ _ p k).mpr ⟨_,_,l,s,j,w⟩⟩

theorem raw_bound (i : V.mem n V.omega) (j : V.mem m V.omega) :
    ∃ k, V.mem k V.omega ∧ V.sub n k ∧ V.sub m k := by
  rcases V.omega_ord.2.2 _ _ i j with rfl|u|u
  · exact ⟨_,i,fun _ a => a,fun _ a => a⟩
  · exact ⟨_,j,V.omega_ord.2.1 _ j _ u,fun _ a => a⟩
  exact ⟨_,i,fun _ a => a,V.omega_ord.2.1 _ i _ u⟩

end IU13B2.Dyadic.InternalTree.Loom
