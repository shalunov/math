import Directed.Endpoints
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


/-- Majority on cylinders, via the checked LeastPredecessor provider.
There is no effectiveness assumption on the target tape. -/
theorem fresh_le (ad : AD M) (X B : Real M) :
    AE (fun Y => TLe X (join B Y) ↔ TLe X B) := by
  by_cases l : TLe X B
  · exact certain fun _ => ⟨fun _ => l,fun _ => l.trans (join_l _ _)⟩
  let G₀ := fun i Y => ¬Finite.Implements (join B Y) i (bit X)
  have d : ChoiceDef M G₀ :=
    fun i y => (Program.implementsD ((RV.const B).join y) i (RV.const _)).neg
  have u (i) : AE (G₀ i) :=
    fun k => (LeastPredecessor.Internal.atom_null i l k).sub fun _ t => not_not.mp t
  apply (all_fair ad d u).mono
  intro Y h
  refine ⟨fun t => ?_,fun q => q.trans (join_l _ _)⟩
  obtain ⟨i,e⟩ := LeastPredecessor.Internal.program_of_le t
  exact (h i e).elim

theorem fresh_ne (ad : AD M) (l : degree X ≠ degree W) :
    AE (fun Y => degree (join X Y) ≠ degree (join W Y)) := by
  apply ((fresh_le ad X W).both (fresh_le ad W X)).mono
  rintro _ ⟨a,b⟩ e
  obtain ⟨u,v⟩ := (degree_eq _ _).mp e
  exact l ((degree_eq _ _).mpr ⟨a.mp ((join_l _ _).trans u),b.mp ((join_l _ _).trans v)⟩)

theorem interchange (X Y W Z : Real M) :
    degree (join (join X Y) (join W Z)) = degree (join (join X W) (join Y Z)) := by
  have u (X Y W Z : Real M) :
      TLe (join (join X Y) (join W Z)) (join (join X W) (join Y Z)) :=
    join_le (join_le ((join_l _ _).trans (join_l _ _)) ((join_l _ _).trans (join_r _ _)))
      (join_le ((join_r _ _).trans (join_l _ _)) ((join_r _ _).trans (join_r _ _)))
  exact (degree_eq _ _).mpr ⟨u X Y W Z,u X W Y Z⟩

theorem Edge.fresh (ad : AD M) (e : Edge J C (join P R) X W)
    (a : StableLabel J X) (b : StableLabel J W) :
    AE (fun Y => Edge J C (join P R) (join X Y) (join W Y)) := by
  apply ((a.both b).both (fresh_ne ad e.2.2)).mono
  rintro Y ⟨⟨p,q⟩,m⟩
  have u (T : Real M) :
      degree (join (join T Y) (join P R)) = degree (join (join T (join P R)) Y) := by
    apply (degree_eq _ _).mpr
    exact ⟨join_le (join_le ((join_l _ _).trans (join_l _ _)) (join_r _ _))
      ((join_r _ _).trans (join_l _ _)),
      join_le (join_le ((join_l _ _).trans (join_l _ _)) (join_r _ _))
        ((join_r _ _).trans (join_l _ _))⟩
  have l : degree (join (join X W) Y) = degree (join (join X Y) (join W Y)) := by
    have y : degree Y = degree (join Y Y) :=
      (degree_eq _ _).mpr ⟨join_l _ _,join_le (TLe.refl _) (TLe.refl _)⟩
    exact (join_eq_degree (rfl : degree (join X W) = _) y).trans (interchange X W Y Y)
  exact ⟨⟨e.1.1.trans (join_l _ _),p.trans e.1.2.1,
    (u X).trans ((congr_join e.1.2.2 Y).trans l)⟩,
    ⟨e.2.1.1.trans (join_l _ _),q.trans e.2.1.2.1,
    (u W).trans ((congr_join e.2.1.2.2 Y).trans l)⟩,m⟩

namespace Design
variable {d : Design M}

theorem proper_law (d : Design M) (ad : AD M) (h : High J P C)
    (v : TLe C V) (p : TLe V X) (m : ¬TLe X V) (q : J V = J X) :
    AC (d.persistent J P C V) (d.persistent J P C X) ∧
    ¬AC (d.persistent J P C X) (d.persistent J P C V) := by
  refine ⟨d.monotone p q,?_⟩
  intro a
  let E := fun Y => Y ≠ X
  have l : baseLaw J C V E := by
    apply (fresh_le ad X V).mono
    rintro _ e _ b _ _ rfl
    exact m (e.mp b)
  have b := a (fun t => E (fstTape t))
    (fun t => (Representation.eqD (fstD t) (RV.const X)).neg)
    ((d.project h).mpr l)
  exact output_atom ((d.project h).mp b) (TLe.refl _) (v.trans p) rfl rfl
end Design

end Directed
