import Inverse.Choose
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

variable {F : Real M → Real M → Prop}

def degreeClosed (F : Real M → Real M → Prop) :=
  ∀ x y z, degree y = degree z → F x y → F x z

def meets (F : Real M → Real M → Prop) (T P Z : Real M) :=
  degree (join P Z) = degree T ∧
    ∀ i, AE (fun U => F (join (share P Z i) U) (join T U))

theorem join_eq_degree (p : degree X = degree Y) (q : degree Z = degree W) :
    degree (join X Z) = degree (join Y W) := by
  obtain ⟨u,v⟩ := (degree_eq _ _).mp p
  obtain ⟨g,h⟩ := (degree_eq _ _).mp q
  exact (degree_eq _ _).mpr ⟨join_le (u.trans (join_l _ _)) (g.trans (join_r _ _)),
    join_le (v.trans (join_l _ _)) (h.trans (join_r _ _))⟩

theorem meetsD (d : BiRegion M F) (a : RV A x) (b : RV A y) (c : RV A z) :
    D A (fun w => meets F (x w) (y w) (z w)) := by
  apply ((V.degree (b.join c)).eq (V.degree a)).and
  apply D.allN
  let i := Num.norm (V.last A)
  let s := shareD b.up c.up i
  apply aeD
  let u := RV.view (V.last A.up.up.up)
  exact d (s.up.up.up.join u) (a.up.up.up.up.join u)

theorem meets.below (h : meets F T P Z) (i : N M) : TLe (share P Z i) T :=
  (share_le (join_l P Z) (join_r _ _) i).trans ((degree_eq _ _).mp h.1).1

theorem meets.recovers (h : meets F T P Z) (g : i ≠ j) :
    degree (join (share P Z i) (share P Z j)) = degree T :=
  (share_join P Z g).trans h.1

/-- The split is available on a cone for any internally definable
degree property at the upper end with full vertical cones. The split
is selected before the fair extension and involves all internal indices. -/
theorem split (ad : AD M) (d : BiRegion M F) (v : degreeClosed F)
    (g : ∀ x, OnCone (F x)) :
    OnCone (fun T => ∃ P Z, meets F T P Z) := by
  apply cone_of_cofinal ad
  · intro Γ A x a
    apply D.exR
    apply D.exR
    exact meetsD d a.up.up (RV.view (V.last A)).up (RV.view (V.last A.up))
  · rintro x y b ⟨P,Z,h,z⟩
    exact ⟨P,Z,h.trans b,fun i => (z i).mono fun U k =>
      v _ _ _ (join_eq_degree b (rfl : degree U = _)) k⟩
  intro B
  obtain ⟨c,k⟩ := fairBound (F:=F) ad d
    (fun q => empty_price (fun x n => n (g x)) q)
  let D := fun w => upperSet F w (join c w)
  have u : Region M D := fun w => upperSetD d w ((RV.const c).join w)
  have a := fubini_out false ad u k
  let Z := join B c
  have h : ChoiceDef M (fun _ x => AE (fun y => D (join x y))) := by
    intro Γ A i x _ r
    apply aeD
    exact u (r.up.up.up.join (RV.view (V.last _)))
  obtain ⟨P,p⟩ := (shares_fair ad Z h (fun _ => a)).exists_mem
  have t : TLe Z (join P Z) := join_r _ _
  refine ⟨join P Z,(join_l B c).trans t,P,Z,rfl,?_⟩
  intro i
  apply (p i).mono
  intro U b
  exact b _ (join_le (((join_r B c).trans t).trans (join_l _ _))
    (join_le ((share_le (join_l _ _) t i).trans (join_l _ _)) (join_r _ _)))

end Inverse
