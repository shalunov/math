import Directed.Stable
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

/-- A counterexample to the singleton conclusion of inv:t:slice,
including a coded lift on the actual conull domain supplied by RR. -/
def BadSlice (J : Real M → M.obj) (a : Real M) :=
  (∀ D₀, AE (fun t => J (join a t) ≠ D₀)) ∧
  (∀ t y, J (join a t) = degree y → ¬TLe (join a t) y) ∧
  ∃ (g : Real M → Real M) (C E : Real M), Field (fun t => (g t).v) ∧
    (∀ t, Reads C t (g t)) ∧ Small E ∧
    (∀ t, ¬AllOpen E t → J (join a t) = degree (g t)) ∧
    (∀ t u, ¬AllOpen E t → ¬AllOpen E u → degree (join a t) = degree (join a u) →
      degree (g t) = degree (g u)) ∧
    (∀ t, ¬AllOpen E t → ¬TLe (join a t) (g t)) ∧
    ∀ y, AE (fun t => degree (g t) ≠ degree y)

theorem bad_slice (ad : AD M) (g : DegreeMap J) (a : Real M)
    (n : ∀ D₀, ¬ Atom J a D₀)
    (d : ∀ t y, J (join a t) = degree y → ¬TLe (join a t) y) : BadSlice J a := by
  have z (D₀) : AE (fun t => J (join a t) ≠ D₀) := by
    intro k
    have w : Thin (fun t => J (join a t) = D₀) k := not_not.mp fun q => n D₀ ⟨k,q⟩
    exact w.sub fun _ h => not_not.mp h
  obtain ⟨f,C,E,r,h,e,b,p⟩ := slice_selection ad g (a:=join a)
    (field_of_def (f:=join a) (fun t => (RV.const a).join t))
  refine ⟨z,d,f,C,E,r,h,e,b,p,fun _ q => d _ _ (b _ q),?_⟩
  intro y
  exact ((random_ae E).both (z (degree y))).mono fun t v u =>
    v.2 ((b t (small_avoid e (TLe.refl _) v.1)).trans u)

/-- AD, ordinary degree invariance and the translated image law give
this alternative unconditionally. In the second case every base on one
cone gives an atomless coded counterexample, not just a single base. -/
theorem stable_or_bad (ad : AD M) (g : DegreeMap J) (t : translated J P) :
    OnCone (StableLabel J) ∨ OnCone (BadSlice J) := by
  rcases cone_dichotomy ad (stableD g) (fun _ _ => stable_transport g) with e|⟨b,p⟩
  · exact .inl e
  obtain ⟨c,q⟩ := avoids_inputs ad g t
  refine .inr ⟨join b c,fun a l => bad_slice ad g a ?_ ?_⟩
  · intro D₀ w
    obtain ⟨Y,r⟩ := (atom_extensions ad g w).exists_mem
    exact p _ (((join_l _ _).trans l).trans (join_l _ _)) r
  exact fun _ => q _ (((join_r _ _).trans l).trans (join_l _ _))

/-- A literal singleton slice dichotomy at cofinally many bases
suffices. Neither the upper-degree comparison nor the conclusion
about stable bases occurs in the local dichotomy. -/
theorem from_slices (ad : AD M) (g : DegreeMap J) (t : translated J P)
    (d : ∀ b, ∃ a, TLe b a ∧
      ((∃ y, AE (fun r => J (join a r) = degree y)) ∨
       AE (fun r => ∃ y, J (join a r) = degree y ∧ TLe (join a r) y))) :
    OnCone (StableLabel J) := by
  rcases stable_or_bad ad g t with h|⟨b,w⟩
  · exact h
  obtain ⟨a,l,⟨y,e⟩|e⟩ := d b
  · obtain ⟨_,u,v⟩ := (e.both ((w a l).1 (degree y))).exists_mem
    exact (v u).elim
  obtain ⟨r,y,p,v⟩ := e.exists_mem
  exact ((w a l).2.1 r y p v).elim
end Labels

end Directed
