import Inverse.Dense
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


def projects (B : Real M) (i : N M) (X : Real M) :=
  ∃ Y, InCyl Y (hi i) ∧ OpenAt B (lo i) (join X Y)

theorem projectsD (B : Real M) : ChoiceDef M (projects B) := by
  intro Γ A i x a b
  apply D.exR
  let y := RV.view (V.last A)
  exact (inCylD y a.hi.up).and (openD (RV.const B) a.lo.up (b.up.join y))

theorem projectsOpen (B : Real M) : OpenSeq (projects B) := by
  rintro i x ⟨y,w,h⟩
  obtain ⟨n,c⟩ := localBank B _ _ h
  exact ⟨n,fun _ e => ⟨y,w,c _ ((Energy.join_agree e (fun _ _ => rfl)).mono (leP _ _))⟩⟩

theorem projectsDense (d : Dense B) : widespread (projects B) := by
  intro i x n
  let m := plus n (lo (hi i))
  obtain ⟨t,e,r⟩ := widespreadBank d (lo i) (join x (sample (hi i))) (ev m)
  obtain ⟨u,v,rfl⟩ := join_surj t
  obtain ⟨l,b⟩ := Energy.agree_parts e
  exact ⟨u,l.mono (leP _ _),v,(sample_mem _).transfer (b.mono (leQ _ _)),r⟩

def sectionAt (B X : Real M) (i : N M) (Y : Real M) := OpenAt B i (join X Y)

theorem sectionAtD (B X : Real M) : ChoiceDef M (sectionAt B X) :=
  fun i y => openD (RV.const B) i ((RV.const X).join y)

theorem sectionOpen (B X : Real M) : OpenSeq (sectionAt B X) := by
  intro i y h
  obtain ⟨k,c⟩ := localBank B _ _ h
  exact ⟨k,fun _ e => c _ (extend_join X e)⟩

theorem sectionDense (h : ∀ i, projects B i X) : widespread (sectionAt B X) := by
  intro i y n
  obtain ⟨z,a,b⟩ := h (cp i (Cyl y n))
  rw [hi_cp] at a
  rw [lo_cp] at b
  exact ⟨z,agreeCyl a,b⟩

/-- A dense intersection in the product and a set residual in every
vertical section meet in each cylinder, even at nonstandard lengths. -/
theorem meet_sections {F : Real M → Prop} (d : Dense B)
    (h : ∀ x, fullCat (fun y => F (join x y))) (w : N M) :
    ∃ z, InCyl z w ∧ AllOpen B z ∧ F z := by
  obtain ⟨x,y,b⟩ := join_surj (sample w)
  obtain ⟨u,a,p⟩ := fusion_near (projectsD B) (projectsOpen B) (projectsDense d) x (lo w)
  obtain ⟨U,r,c⟩ := h u
  have m : ChoiceDef M (OpenAt U) := fun i y => openD (RV.const U) i y
  obtain ⟨v,e,q⟩ := fusion_near (mixD (sectionAtD B u) m) (mixLocal (sectionOpen B u) (localBank U))
    (mixDense (sectionDense p) (widespreadBank r)) y (lo w)
  refine ⟨join u v,(sample_mem w).transfer (by rw [b]; exact (Energy.join_agree a e).mono (leP _ _)),fun i =>
    (mixZero (sectionAt B u) (OpenAt U) i v).mp (q (cp 0 i)),c _ (fun i => (mixOne (sectionAt B u) (OpenAt U) i v).mp (q (cp 1 i)))⟩

theorem full_product (ad : AD M) {F : Real M → Prop} (d : Region M F)
    (h : ∀ x, fullCat (fun y => F (join x y))) : fullCat F := by
  rcases category_alternative ad d with r|⟨w,B,e,c⟩
  · exact r
  obtain ⟨z,p,q,g⟩ := meet_sections e h w
  exact (c z p q g).elim

end Inverse
