import RR.ModelGridNoTail
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {τ : N M}
variable {o : Op M} {e : N M} {baseTape : Real M}

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

variable {α β γ δ ε ζ η : Fn M}

open Listing.Lottery
variable {W E : Real M} {G : Real M → Real M}

/-- A positive event on the recovery tape suffices. The proof uses the
definable bounded-use stages of the same positive reader, including on
exceptional input words. -/
theorem recover_random (v : FixedPoint (lawMap baseTape o) g) (p : Program o)
    (b : law baseTape U = record g) (w : Brackets f) (c : Cube f)
    (z : Below (record f) R) (q : Below (record g) (record f))
    (i : ¬Below (record f) (record g)) (t : Small E)
    (d : ∀ x, ¬AllOpen E x → TLe (name (law baseTape U) (reader M) x) (G x))
    (y : Positive (fun x => ¬AllOpen E x ∧ Recovers G R x)) :
    ∃ x r, ¬AllOpen E x ∧ TLe r (G x) ∧ MartinLof (name (law baseTape U) (reader M) x) r := by
  obtain ⟨k₀,y⟩ := y
  obtain ⟨D,h,l⟩ := law_names baseTape U
  obtain ⟨H,h₀,h₁,k⟩ := restrict_expensive t h y
  obtain ⟨p₀,J,T,V,h₂,h₃,h₄,prices⟩ := priced_saving v w c z i q b
  apply Classical.byContradiction
  intro u
  have bad : ¬∃ x r, ¬AllOpen H x ∧ TLe r (G x) ∧ MartinLof (name (law baseTape U) (reader M) x) r :=
    fun ⟨x,r,m,a,o⟩ => u ⟨x,r,h₁ _ m,a,o⟩
  obtain ⟨n,_,f₀⟩ := quick_tail l h h₀ (fun x r => d x (h₁ _ r)) k bad
    w.inside h₂ h₃ h₄
  rw [b] at f₀
  exact no_grid_tail v p w prices n (S (S (S k₀))) f₀

theorem represented_random (v : FixedPoint (lawMap baseTape o) g) (p : Program o)
    (b : law baseTape U = record g) (s : Assembly.Represented baseTape W U R E G)
    (t : Small E) (d : ∀ x, ¬AllOpen E x → TLe (name (law baseTape U) (reader M) x) (G x)) :
    ∃ x r, ¬AllOpen E x ∧ TLe r (G x) ∧ MartinLof (name (law baseTape U) (reader M) x) r := by
  obtain ⟨a,_,_,f,w,c,_,z,_,q,i,_⟩ := s
  rw [b] at q i
  exact recover_random v p b w c z q i t d ⟨_,a.2.1⟩

theorem tape_choice (b : Real M) :
    ∃ W : Real M, ∀ U, OpenMass.Catalog W U → ∀ G E R, Small E →
      (∀ x, ¬AllOpen E x → TLe (name (law b U) (reader M) x) (G x)) →
      Assembly.Represented b W U R E G →
      ∃ x r, ¬AllOpen E x ∧ TLe r (G x) ∧ MartinLof (name (law b U) (reader M) x) r := by
  obtain ⟨o,p⟩ := grid_program M
  obtain ⟨g,W,v,_,a,_⟩ := law_coding b o
  exact ⟨W,fun U c _ _ _ t d s => represented_random v p (a U c) s t d⟩

end RR.Internal.Cubical
