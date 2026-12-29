import RR.ModelGridProgram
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

theorem coded_rows (s : SeqDef M F) (b : ∀ i z, F i z → Level h z) (n : N M) :
    ∃ w, (∀ i z, sectionAt w i z ↔ i < n ∧ F i z) ∧
      gridSize (sectionAt w) n = gridSize F n ∧
      ∀ f, Inside f → score (sectionAt w) h n f = score F h n f := by
  obtain ⟨w,y⟩ := bounded_code (SeqDef.row (pairsD s) n) (pairs_bound b _)
  have e (i z) : sectionAt w i z ↔ i < n ∧ F i z := by
    rw [sectionAt,y]
    constructor
    · rintro ⟨j,r,k,d,t⟩
      obtain ⟨rfl,rfl⟩ := cp_inj k
      exact ⟨d,t⟩
    exact fun p => ⟨_,_,rfl,p⟩
  have r (i) (p : i < n) : sectionAt w i = F i := by
    funext z
    exact propext ((e _ _).trans (and_iff_right p))
  refine ⟨w,e,?_,fun f p => ?_⟩
  · rw [rows_total (sectionD _) (d:=h) (fun i z c => b _ _ ((e i z).mp c).2),rows_total s b]
    exact Listing.Lottery.sigma_eq (count_in (sectionD _)) (count_in s)
      (fun i t => congrArg count (r i t))
  have k : energy (sectionAt w) h n = energy F h n :=
    Listing.Lottery.sigma_eq (term_rows (sectionD _) h) (term_rows s h)
      (fun i t => by rw [r i t])
  have q : accum (fun i => accum (weighted (sectionAt w) f i) h) n =
      accum (fun i => accum (weighted F f i) h) n :=
    Listing.Lottery.sigma_eq (weighted_rows (sectionD _) p h) (weighted_rows s p h)
      (fun i t => by
        have d : weighted (sectionAt w) f i = weighted F f i := by
          funext j
          rw [weighted,weighted,r i t]
        rw [d])
  rw [score,score,q,Energy.reserve,Energy.reserve,k]

def table (B : Real M) (f g : Fn M) (τ n h m : N M) :=
  testRow B (trim (reader M) n) f g (ev τ) n m h

theorem lift_sub (p : Valid B τ m k₀ d n h w l)
    (s : Lists (Outside x y) (pow (plus x y)) g)
    (u : n ≤ y) (v : h ≤ z) (f : Fn M)
    (i r : N M) (b : i < pow (plus x y)) (q : Level z r)
    (t : clipped w h (project (look l) (plane f g) d n i) (pref h r)) :
    table B f g τ y z m i r := by
  obtain ⟨a,b₀,c,_,e⟩ := p
  obtain ⟨j,y₀,k,_,r₀⟩ := s.has b
  have t₀ := project_spec c (plane f g) i
  have h₀ := e _ t₀.1 _ t
  rw [t₀.2] at h₀
  exact (event_row _ _ _ _ _ _ _ _ _).mpr
    ⟨q,by rw [k,hi_cp]; exact r₀,event_later a b₀ v u h₀⟩

end RR.Internal.Cubical
