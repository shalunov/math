import Inverse.Fan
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

variable {F : Real M → Real M → Prop} {J : Real M → M.obj}

def eligible (F : Real M → Real M → Prop) (J : Real M → M.obj)
    (B P R X T Y : Real M) :=
  inFiber J B (join P R) T Y ∧ TLe (join B X) Y ∧ ¬TLe Y (join B X) ∧ F X Y

def request (F : Real M → Real M → Prop) (J : Real M → M.obj)
    (B P R X T : Real M) := ∃ Y, eligible F J B P R X T Y

theorem eligibleD {v : Γ → Real M} (d : BiRegion M F) (g : DegreeMap J) (B P : Real M)
    (r : RV A x) (s : RV A y) (t : RV A z) (w : RV A v) :
    D A (fun a => eligible F J B P (x a) (y a) (z a) (v a)) := by
  let u := (RV.const P).join r
  let c := (RV.const B).join s
  exact ((D.TLe (RV.const B) w).and (((g.1.graph w).eq (V.degree u)).and
    ((V.degree (w.join u)).eq (V.degree t)))).and
    ((D.TLe c w).and ((D.TLe w c).neg.and (d s w)))

theorem requestD (d : BiRegion M F) (g : DegreeMap J) (B P : Real M) :
    Three M (request F J B P) := by
  intro Γ A r s t u v w
  apply D.exR
  exact eligibleD d g B P u.up v.up w.up (RV.view (V.last _))

theorem request_closed (F : Real M → Real M → Prop) (J : Real M → M.obj)
    (B P R : Real M) : degreeClosed (request F J B P R) := by
  rintro x t u e ⟨y,⟨l,a,c⟩,q⟩
  exact ⟨y,⟨l,a,c.trans e⟩,q⟩

theorem request_full (ad : AD M) (g : DegreeMap J) (h : translated J P)
    (t : ∀ x, OnCone (F x)) (B X : Real M) :
    AE (fun r => OnCone (request F J B P r X)) := by
  obtain ⟨c,u⟩ := t X
  obtain ⟨z,m⟩ := (random_ae (join B X)).exists_mem
  obtain ⟨k,p⟩ := absorption ad g h (join (join B X) (join c z))
  apply p.mono
  intro r v
  refine ⟨join k (join P r), fun T l => ?_⟩
  obtain ⟨Y,j,w,s⟩ := v T l
  have a := (join_l _ _).trans j
  have b := (join_r _ _).trans j
  exact ⟨Y,⟨(join_l _ _).trans a,w,s⟩,a,
    fun e => random_not_le m (((join_r _ _).trans b).trans e),
    u Y ((join_l _ _).trans b)⟩

/-- The full internal sequence G is selected in M. The two names S,Z
are shared by every position and give lower names via the delayed masks. -/
def array (F : Real M → Real M → Prop) (J : Real M → M.obj)
    (B P R T S Z : Real M) (G : M.obj) :=
  degree (join S Z) = degree T ∧
  ∀ i, eligible F J B P R (share S Z i) T (entry M G i)

theorem array_exists (ad : AD M) (g : DegreeMap J) (h : translated J P)
    (d : BiRegion M F) (t : ∀ x, OnCone (F x)) (B : Real M) :
    ∃ k, AE (fun r => ∀ T, TLe (join k (join P r)) T →
      ∃ S Z G, array F J B P r T S Z G) := by
  obtain ⟨k,p⟩ := fanUpper ad (requestD d g B P) (request_closed _ _ _ _)
    (request_full ad g h t B)
  refine ⟨k,p.mono ?_⟩
  intro r w T l
  obtain ⟨S,Z,e,q⟩ := w T ((join_le (join_l _ _) ((join_r _ _).trans (join_r _ _))).trans l)
  have a : ChoiceDef M (fun i => eligible F J B P r (share S Z i) T) :=
    fun i y => eligibleD d g B P (RV.const r) (shareD (RV.const S) (RV.const Z) i)
      (RV.const T) y
  obtain ⟨G,u⟩ := real_choice ad a q
  exact ⟨S,Z,G,e,u⟩

end Inverse
