import RR.ModelGridRandom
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
variable {o : Op M} {e : N M} {baseTape : Real M}

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

variable {α β γ δ ε ζ η : Fn M}

open Listing.Lottery

/-- Choose the source tape before a catalog, a degree representative,
an exceptional set or a recovered record is supplied. -/
theorem random_tape (ad : AD M) (b : Real M) :
    ∃ W : Real M, ∀ U, OpenMass.Catalog W U →
      let a := name (law b U) (reader M)
      ∀ (G : Real M → Real M) (E R : Real M), Field (fun x => (G x).v) → Small E →
        (∀ x, ¬AllOpen E x → TLe (a x) (G x) ∧ ¬TLe (G x) (a x)) →
        Positive (fun x => ¬AllOpen E x ∧ Recovers G R x) →
        ∃ x r, ¬AllOpen E x ∧ TLe r (G x) ∧ MartinLof (a x) r := by
  obtain ⟨o,p⟩ := grid_program M
  obtain ⟨g,W,v,_,c,_⟩ := law_coding b o
  obtain ⟨L,y,D,_,h,_,_,z⟩ := Energy.law_extraction ad b W
  refine ⟨W,fun U s G E R t e l r => ?_⟩
  have m : law b L = law b U := (c _ y).trans (c _ s).symm
  rw [m] at z
  obtain ⟨H,t₀,d₀,d₁⟩ := small_union h e
  obtain ⟨r₀,r⟩ := r
  have k : ¬Thin (fun x => ¬AllOpen H x ∧ Recovers G R x) (S r₀) := by
    intro d
    have y : Thin (AllOpen H) (S r₀) := ⟨H,t₀ _,fun _ z => z _⟩
    exact r ((y.either d).sub (fun _ u => or_iff_not_imp_left.mpr (fun a => ⟨a,u.2⟩)))
  rcases z G H R t t₀ d₀ (fun x u => l x (d₁ x u)) ⟨_,k⟩ with
    ⟨x,r,u,w,f⟩|⟨_,_,f,w,i,_,q,_,j,a₀,_⟩
  · exact ⟨x,r,d₁ _ u,w,f⟩
  rw [c U s] at j a₀
  exact recover_random v p (c U s) w i q j a₀ e (fun x t => (l _ t).1) ⟨r₀,r⟩

end RR.Internal.Cubical
