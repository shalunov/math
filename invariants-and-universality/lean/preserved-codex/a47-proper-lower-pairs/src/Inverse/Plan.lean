import Inverse.Minima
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

variable {G₀ D₀ H : M.obj} {J L : Real M → M.obj} {E : Real M}

/-- A degree property for each position, fixed before choosing the digit
tape. The witness R is only local to this position. -/
def ready (Q T U Y : Real M) :=
  ∃ R, degree (join T R) = degree Y ∧ configuration (join Q (join U R)) Y

def familyRow (Q T U Y W : Real M) :=
  ∃ R, degree (join T R) = degree Y ∧ rowCode (join Q (join U R)) Y W

theorem readyD (Q T : Real M) : BiRegion M (ready Q T) := by
  intro Γ A x y a b
  apply D.exR
  let r := RV.view (V.last A)
  exact ((V.degree ((RV.const T).join r)).eq (V.degree b.up)).and
    (configurationD ((RV.const Q).join (a.up.join r)) b.up)

theorem readyClosed (Q T : Real M) : degreeClosed (ready Q T) := by
  rintro x y z e ⟨r,u,t⟩
  exact ⟨r,u.trans e,configuration_closed _ _ _ e t⟩

theorem familyRowD (Q T : Real M) (a : RV A x) (b : RV A y) (c : RV A z) :
    D A (fun v => familyRow Q T (x v) (y v) (z v)) := by
  apply D.exR
  let r := RV.view (V.last A)
  exact ((V.degree ((RV.const T).join r)).eq (V.degree b.up)).and
    (rowCodeD ((RV.const Q).join (a.up.join r)) b.up c.up)

theorem ready.row (p : ready Q T U Y) : ∃ W, familyRow Q T U Y W := by
  obtain ⟨R,g,x,d,h⟩ := p
  exact ⟨join x (bankTape M d),R,g,x,d,rfl,h⟩

theorem family_of_lower (e : degree (join T R) = degree Y) (p : KCut (join Q (join U R)) Y C) :
    family Q T U Y C := by
  have r := (join_r _ _).trans p.1
  exact ⟨p.lower (join_l _ _),(join_l _ _).trans r,(degree_eq _ _).mpr
    ⟨join_le ((join_l _ _).trans ((degree_eq _ _).mp e).1) p.2.1,
     ((degree_eq _ _).mp e).2.trans (join_le (join_l _ _)
       (((join_r _ _).trans r).trans (join_r _ _)))⟩⟩

theorem familyRow.atIndex (p : familyRow Q T U Y W) (i : N M) :
    family Q T U Y (memberAt W i) := by
  obtain ⟨R,e,r⟩ := p
  exact family_of_lower e (r.member i)

theorem familyRow.common (p : familyRow Q T U Y W) :
    ∃ m, family Q T U Y m ∧ (∀ i, degree m ≠ degree (memberAt W i)) ∧
      ∀ i j, i ≠ j → degree (memberAt W i) ≠ degree (memberAt W j) ∧
      degree (join (memberAt W i) (memberAt W j)) = degree Y ∧
      glb (memberAt W i) (memberAt W j) m := by
  obtain ⟨R,e,r⟩ := p
  obtain ⟨m,v,f⟩ := r.meet
  exact ⟨m,family_of_lower e v,f⟩

theorem familyRow.none (p : familyRow Q T U Y W) (s t : N M) :
    decoder (memberAt W s) (memberAt W t) = none := by
  obtain ⟨_,_,r⟩ := p
  exact r.none s t

def lowerPlan (J : Real M → M.obj) (Q T P Z : Real M) :=
  (∀ Y, TLe T Y → readsUpper J Y) ∧ degree (join P Z) = degree T ∧
  AE (fun R => ∀ i, ready Q T (share P Z i) (join T R))

theorem lower_plan (ad : AD M) (f : MapsDegrees M H) (v : doubleBound L)
    (h : translated (pull M H) B) (Q : Real M) :
    OnCone (fun T => ∃ P Z, lowerPlan (composed M H L) Q T P Z) := by
  have d : BiRegion M (fun x => configuration (join Q x)) :=
    fun x y => configurationD ((RV.const Q).join x) y
  obtain ⟨b,r⟩ := split ad d (fun _ => configuration_closed _) (fun _ => simultaneous_K ad _)
  obtain ⟨c,w⟩ := actual_minimum ad f v h
  refine ⟨join b c,fun T g => ?_⟩
  obtain ⟨P,Z,p,t⟩ := r T ((join_l _ _).trans g)
  refine ⟨P,Z,fun Y l => w Y (((join_r _ _).trans g).trans l),p,?_⟩
  apply all_fair ad
  · exact fun i x => readyD Q T (shareD (RV.const P) (RV.const Z) i) ((RV.const T).join x)
  exact fun i => (t i).mono (fun R e => ⟨R,rfl,e⟩)

end Inverse
