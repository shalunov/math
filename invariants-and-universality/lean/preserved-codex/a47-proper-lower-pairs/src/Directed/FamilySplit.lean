import Directed.FamilyMasks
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
open RR.Internal.Consumer
variable {I K D₀ : M.obj} {v : Γ → M.obj}
variable {D : Real M → Prop} {F : Real M → Real M}

def cut (F : Real M → Real M) (rev : Bool) (u : Real M) := fun w => F (weave rev u w)

theorem degree_weave (rev : Bool) (B X Y : Real M) :
    degree (join (join B X) Y) = degree (join B (weave rev X Y)) := by
  apply (degree_eq _ _).mpr
  cases rev
  · exact ⟨join_le (join_le (join_l _ _) ((join_l _ _).trans (join_r _ _)))
      ((join_r _ _).trans (join_r _ _)),
      join_le ((join_l _ _).trans (join_l _ _))
        (join_le ((join_r _ _).trans (join_l _ _)) (join_r _ _))⟩
  exact ⟨join_le (join_le (join_l _ _) ((join_r _ _).trans (join_r _ _)))
    ((join_l _ _).trans (join_r _ _)),join_le ((join_l _ _).trans (join_l _ _))
      (join_le (join_r _ _) ((join_r _ _).trans (join_l _ _)))⟩

theorem Rows.sectionAt (r : Rows B k F D) (rev : Bool) (u : Real M)
    (h : AE (part rev D u)) :
    Rows (join B u) k (cut F rev u) (part rev D u) := by
  refine ⟨field_of_def (fun w => r.field.graph (weaveD rev (RV.const u) w)),
    fun w => r.region (weaveD rev (RV.const u) w),h,fun _ t => r.unique _ t,?_⟩
  intro x y a b e
  exact r.transfer _ _ a b ((degree_weave rev B u x).symm.trans
    (e.trans (degree_weave rev B u y)))

theorem Rows.sections (ad : AD M) (r : Rows B k F D) (rev : Bool) :
    AE (fun u => Rows (join B u) k (cut F rev u) (part rev D u)) :=
  (fubini_out rev ad r.region r.full).mono fun u => r.sectionAt rev u

def Dominates (B : Real M) (k : N M) (F : Real M → Real M) (x : Real M) :=
  Covers (join B x) k F x

theorem Rows.of_sections (ad : AD M) (r : Rows B k F D)
    (t : ∀ rev, AE (fun u => AE (Covers (join B u) k (cut F rev u)))) :
    AE (Dominates B k F) := by
  have d : Region M (Dominates B k F) :=
    fun x => coversD r.field ((RV.const B).join x) (Num.const k) x
  have p : BiRegion M (fun w u => Covers (join B w) k F (join u w)) :=
    fun w u => coversD r.field ((RV.const B).join w) (Num.const k) (u.join w)
  have q := ae_reverse ad p (t true)
  apply fubini_in false ad d
  apply ((t false).both q).mono
  rintro u ⟨a,b⟩
  apply (a.both b).mono
  rintro w ⟨h,l⟩ i v
  have e : TLe (join B u) (column (F (join u w)) i) := h i v
  exact join_le ((join_l _ _).trans e)
    (join_le ((join_r _ _).trans e) ((join_r _ _).trans (l i v)))

def FailedSection (B : Real M) (k : N M) (F : Real M → Real M)
    (D : Real M → Prop) (rev : Bool) (u : Real M) :=
  Rows (join B u) k (cut F rev u) (part rev D u) ∧
    AE (Fails (join B u) k (cut F rev u) (part rev D u))

theorem Rows.split (ad : AD M) (r : Rows B k F D) :
    AE (Dominates B k F) ∨ ∃ rev, Positive (FailedSection B k F D rev) := by
  apply or_iff_not_imp_right.mpr
  intro h
  apply r.of_sections ad
  intro rev
  have a : AE (fun u => ¬ FailedSection B k F D rev u) := by
    intro i
    have p : Thin (FailedSection B k F D rev) i :=
      not_not.mp fun v => h ⟨rev,i,v⟩
    exact p.sub fun _ e => not_not.mp e
  apply ((r.sections ad rev).both a).mono
  rintro u ⟨l,v⟩
  exact (l.dichotomy ad).resolve_right fun t => v ⟨l,t⟩

end Labels

end Directed
