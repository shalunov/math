import Inverse.Lift
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

/-- The single scalar section, with no mask variables or row choices. -/
def scalar (B G : Real M) := hidden B G (join B G)

theorem scalarD : BiRegion M scalar :=
  fun u v => hiddenD u v (u.join v)

def pairedScalar (B R : Real M) :=
  ∃ X Y, R = join X Y ∧ scalar (join B X) Y

theorem pairedScalarD (B : Real M) : Region M (pairedScalar B) := by
  intro Γ A x a
  apply D.exR
  apply D.exR
  let u := (RV.view (V.last A)).up
  let v := RV.view (V.last A.up)
  exact (Representation.eqD a.up.up (u.join v)).and (scalarD ((RV.const B).join u) v)

theorem pairedScalar_iff :
    pairedScalar B (join X Y) ↔ scalar (join B X) Y := by
  constructor
  · rintro ⟨U,V,p,q⟩
    obtain ⟨rfl,rfl⟩ := join_inj p
    exact q
  exact fun p => ⟨X,Y,rfl,p⟩

theorem scalar.transport (a : scalar B G) (e : degree (join B G) = degree Y) : hidden B G Y := by
  apply AE.mono a
  intro r h v s p q
  have d := join_le (((degree_eq _ _).mp e).2.trans (join_l (join B G) r)) (join_r _ _)
  exact h _ _ (p.trans d) (q.trans d)

/-- No uniformization of the scalar dense codes is needed. -/
theorem masked_configuration (ad : AD M) (a : fullCat (scalar B))
    (b : ∀ x, fullCat (scalar (join B x))) :
    ∃ P Z, configuration B (top B P Z) := by
  obtain ⟨U,du,u⟩ := a
  obtain ⟨V,dv,v⟩ := full_product ad (pairedScalarD B) (fun x => by
    obtain ⟨W,d,t⟩ := b x
    exact ⟨W,d,fun y h => pairedScalar_iff.mpr (t y h)⟩)
  obtain ⟨P,Z,⟨p,g⟩,h,q⟩ := choose_masks B du dv
  have m (i) : hidden (cutAt B P Z i) (share P Z (S i)) (top B P Z) := by
    exact (pairedScalar_iff.mp (v _ (q i))).transport (presentation _ _ _ (ne_of_lt (next _)))
  obtain ⟨D₀,r,_⟩ := build_row ad (TLe.refl B) p g (u _ h) m
  exact ⟨P,Z,B,D₀,r⟩

/-- Failure to build K on a cone would force a full cylinder of
scalar failures up to a coded meagre set at a single high base. -/
def scalarFailure (Q : Real M) :=
  ∃ B w U, TLe Q B ∧ Dense U ∧ ∀ G, InCyl G w → AllOpen U G → ¬scalar B G

theorem configuration_or_scalar (ad : AD M) (Q : Real M) :
    OnCone (configuration Q) ∨ scalarFailure Q := by
  by_cases s : ∀ B, TLe Q B → fullCat (scalar B)
  · left
    apply cone_of_cofinal ad _ (fun v => configurationD (RV.const Q) v) (configuration_closed Q)
    intro r
    let B := join Q r
    have l : TLe Q B := join_l _ _
    obtain ⟨P,Z,X,D₀,w⟩ := masked_configuration ad (s B l)
      (fun x => s (join B x) (l.trans (join_l _ _)))
    exact ⟨_,(join_r _ _).trans (join_l _ _),X,D₀,row_lower w l⟩
  obtain ⟨B,t⟩ := Classical.not_forall.mp s
  obtain ⟨l,n⟩ := not_imp.mp t
  obtain ⟨w,U,d,q⟩ := (category_alternative ad
    (F:=scalar B) (fun v => scalarD (RV.const B) v)).resolve_left n
  exact .inr ⟨B,w,U,l,d,q⟩

end Inverse
