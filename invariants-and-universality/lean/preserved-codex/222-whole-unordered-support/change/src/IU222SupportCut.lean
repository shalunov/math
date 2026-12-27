import IU222TaggedResidue
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600

open Directions Likelihood

variable {G : M.obj} {x C E : Real M} {n k d : N M} {f : Fn M}

def Compared (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (a : N M) :=
  let P := Domain k f n E
  let X := residual k
  let Y := observe k f (received G T)
  let Z := observe k f (shifted G n a T)
  Readout P X Y Z ∧ (∀ r, P r → Z r = Y (lifted k f G n a r)) ∧
    ∀ b d g, 0 < d → Chart d g → CommonDistance P X Y Z b d g ∧ AE M (SquareChange P X Y Z b d g)

structure Remaining (x : Real M) (n : N M) (G : M.obj) (C E : Real M) (k : N M) (f : Fn M) :
    Prop where
  problem : Obstruction x n G C E
  diffuse : ∀ j, ∃ m, ∀ w, Level m w → Thin (Seen G E n w) j
  core : ∀ P, Region M P → ConullOn (Orbit x (Residue P G x E n))
  failure : ¬Eventual G n
  chart : Chart k f
  size : n ≤ pow k
  positive : ¬Vanishes (Domain k f n E)
  normalized : ∀ m, units (Domain k f n E) (plus k m) ≤ stretch n m ∧
      stretch n m ≤ S (units (Domain k f n E) (plus k m))
  lifted : ∀ a P, Region M P →
      Adjacent (units (fun r => Domain k f n E r ∧ P (lifted k f G n a r)))
        (units (fun r => Domain k f n E r ∧ P r))
  comparison : ∀ T, Indices M T → ∀ a, Compared k f G E n T a
  systems : ∀ d, 0 < d → pow (S n) < pow d → eight M < pow d →
    ∃ g p T U V₀, Chart d g ∧ Chart (twice d) p ∧ ProfileResidue k f G E n d T U V₀ g p

theorem Remaining.instance_exists (t : Remaining x n G C E k f) :
    ∃ d g p T U V₀, Chart d g ∧ Chart (twice d) p ∧ ProfileResidue k f G E n d T U V₀ g p := by
  let a := S (S (1:N M))
  let b := plus (S n) a
  have v : pow a = eight M := by
    unfold a pow
    rw [show (1:N M) = S 0 from rfl,stretch_s,stretch_s,stretch_s,stretch_zero]
    rfl
  refine ⟨S b,t.systems _ (ltS.mpr (zle _)) (llt (power_inc (leP _ _)) (scale_step _)) ?_⟩
  rw [← v]
  exact llt (power_inc (leQ _ _)) (scale_step _)

/-- The second alternative is still open. The first alternative has
the original three propositions on this very model. -/
theorem support_or_persistent (M : Model.{u}) (ad : AD M) :
    (FiniteSlices M ∧ Unordered M ∧ Singleton M) ∨
      ∃ x n G C E k f, Remaining (M:=M) x n G C E k f := by
  rcases support_or_residue M ad with q|⟨x,n,G,C,E,o,w,c⟩
  · exact .inl q
  obtain ⟨k,f,h,l,u,m,j,a⟩ := obstruction_posterior ad o
  refine .inr ⟨x,n,G,C,E,k,f,o,w,c,Expansion.no_revelation ad o,h,l,u,m,j,?_,?_⟩
  · intro T t A
    obtain ⟨r,p⟩ := (a T t).1 A
    have z := tagged_change o h t A
    exact ⟨r,p,fun b _ _ d g => ⟨common_distance ad z b d g,square_change ad z b d g⟩⟩
  intro d v z e
  obtain ⟨T,U,V₀,t⟩ := triple_labels ad o v z
  obtain ⟨g,u⟩ := level_count d
  obtain ⟨p,y⟩ := level_count (twice d)
  have h₁ : Chart d (val M g) := ⟨fnVal M g,u⟩
  have h₂ : Chart (twice d) (val M p) := ⟨fnVal M p,y⟩
  exact ⟨_,_,T,U,V₀,h₁,h₂,profile_residue ad o h l h₁ h₂ e t⟩

end IU222FO.Decode
