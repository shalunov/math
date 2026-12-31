import Directed.ActualExperiment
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


namespace Labels
variable {A₀ D₀ E₀ : Real M}

/-- No appeal to an external countable union. Every mask below the
base works on the same conull domain, including nonstandard indices. -/
theorem all_masks (ad : AD M) (m : Small E₀) (B : Real M) :
    AE (fun t => ¬AllOpen E₀ t ∧
      ∀ c, TLe c B → ¬AllOpen E₀ (Inverse.toggle t c)) := by
  have h : AE (fun t => ¬AllOpen E₀ t) :=
    (random_ae E₀).mono (fun _ => small_avoid m (TLe.refl _))
  let K := fun i t => ¬AllOpen E₀ (Inverse.toggle t (Program.readout B i))
  have d : ChoiceDef M K :=
    fun i x => (allOpenD (RV.const E₀) (toggleD x (Program.readoutD (RV.const B) i))).neg
  have p (i) : AE (K i) := fun k => flip_thin (Program.readout B i) (h k)
  apply (h.both (all_fair ad d p)).mono
  rintro t ⟨e,l⟩
  refine ⟨e,fun c y => ?_⟩
  obtain ⟨j,q⟩ := Finite.compile y
  have u := l j
  simpa only [K,Program.readout_exact q] using u

theorem masked_equiv (x : Real M) (h : TLe C B) :
    degree (join B x) = degree (join B (Inverse.toggle x C)) := by
  apply (degree_eq _ _).mpr
  refine ⟨join_le (join_l _ _) ?_,
    join_le (join_l _ _) (toggle_le (join_r _ _) (h.trans (join_l _ _)))⟩
  have t := toggle_le (join_r B (Inverse.toggle x C))
    (h.trans (join_l B (Inverse.toggle x C)))
  rwa [toggle_cancel] at t

/-- Local coded data only. The pair of equivalent representatives
would have to fail every decoder of the fixed base simultaneously. -/
def MaskFailure (B : Real M) :=
  ∃ (f : Real M → Real M) (C E : Real M),
    Field (fun x => (f x).v) ∧ (∀ x, Reads C x (f x)) ∧ Small E ∧
    (∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree (join B x) = degree (join B y) →
      degree (f x) = degree (f y)) ∧
    (∀ Y, AE (fun x => degree (f x) ≠ degree Y)) ∧
    AE (fun x => ¬AllOpen E x ∧ ∀ c, TLe c B →
      let y := Inverse.toggle x c
      ¬AllOpen E y ∧ degree (f x) = degree (f y) ∧
      ¬TLe B (join (f x) (f y)) ∧
      ∀ e, ¬Finite.Implements (join (f x) (f y)) e (bit B))

theorem obstruction (ad : AD M) (t : BadSlice J B) (h : TLe X B)
    (p : ∀ Y, TLe B Y → ¬ComputesFixed J X Y) : MaskFailure B := by
  obtain ⟨_,_,f,C,E,l,v,k,s,d,_,q⟩ := t
  refine ⟨f,C,E,l,v,k,d,q,?_⟩
  apply (all_masks ad k B).mono
  rintro x ⟨w,y⟩
  refine ⟨w,fun c u => ?_⟩
  have b := y c u
  have a := d _ _ w b (masked_equiv x u)
  have r : TLe (join (f x) (f (Inverse.toggle x c))) (f x) :=
    join_le (TLe.refl _) ((degree_eq _ _).mp a).2
  have n : ¬TLe B (join (f x) (f (Inverse.toggle x c))) :=
    fun z => p _ (join_l B x) ⟨f x,s x w,h.trans (z.trans r)⟩
  exact ⟨b,a,n,fun _ e => n (implement_le e)⟩

theorem high_masks (ad : AD M) (g : DegreeMap J) (t : translated J P)
    (a : OnCone (BadSlice J)) : OnCone (M:=M) MaskFailure := by
  obtain ⟨b,l⟩ := a
  obtain ⟨X,r⟩ := (random_ae P).exists_mem
  obtain ⟨c,u⟩ := avoids_fixed ad g t (random_not_le r)
  refine ⟨join b (join X c),fun B y => ?_⟩
  have h := (join_r _ _).trans y
  exact obstruction ad (l _ ((join_l _ _).trans y)) ((join_l _ _).trans h)
    fun Y e => u Y (((join_r _ _).trans h).trans e)

theorem stable_or_mask_failure (ad : AD M) (g : DegreeMap J) (t : translated J P) :
    OnCone (StableLabel J) ∨ OnCone (M:=M) MaskFailure :=
  (stable_or_bad ad g t).imp_right (high_masks ad g t)

end Labels

end Directed
