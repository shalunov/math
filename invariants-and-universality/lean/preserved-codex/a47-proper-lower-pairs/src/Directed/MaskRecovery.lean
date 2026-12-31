import Directed.MaskTags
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


namespace MaskRead
open RR.Internal.Consumer RR.Internal.Listing.Path
variable {D : Real M → Prop} {F : Real M → Real M}
variable {L : Engine M} {r : Op M}
set_option maxHeartbeats 1800000

open Labels
open Energy

theorem recovery_table (ad : AD M) (h : Rows B k F D) (v : Numbered k F)
    (n : N M) (p : fourthPower M ≤ S n) :
    ∃ (T : N M → Real M → Real M) (r : Op M),
      FamilyD M T ∧ (∀ i x, TLe (T i x) (column (F x) i)) ∧
      ∀ C, Thin (fun x => ¬ReadsMask r (recordsFor T k) C x) n := by
  obtain ⟨L₀,d,a,t⟩ := v
  let E := fun x => D x ∧ ∀ i, i < k → ∃ n, L₀ i n x
  have z : Separates E k (tagged L₀ F) := by
    intro x y u w i j b _ q
    obtain ⟨rfl,g,l⟩ := tagged_inj q
    have e := number_spec d (w.2 i b)
    rw [←g] at e
    exact ⟨rfl,t i b _ x y (number_spec d (u.2 i b)) e l⟩
  have f : FamilyD M (tagged L₀ F) := taggedD d h.field
  obtain ⟨r,l⟩ := tagged_decoder ad f (h.full.both a) z
    (transfer_tags h (D₀:=E) (fun _ w => w.1) L₀)
    (fun x _ i _ => tagged_root _ _ i x) n p
  exact ⟨_,r,f,fun _ _ => tagged_le _ _ _,l⟩

theorem no_failed_mask (ad : AD M) (h : Rows B k F D) (v : Numbered k F)
    (w : AE (Fails B k F D)) : False := by
  obtain ⟨T,r,_,l,z⟩ := recovery_table ad h v (eighth M) (refl _)
  have u : ∃ x, Fails B k F D x ∧ ReadsMask r (recordsFor T k) B x := by
    apply Classical.byContradiction
    intro e
    have q := (w (S 1)).either (cheaper (z B) (le_of_lt (next (S 1))))
    apply not_thin_univ M
    exact q.sub fun x _ => or_iff_not_imp_left.mpr fun n a => e ⟨x,not_not.mp n,a⟩
  obtain ⟨x,⟨_,i,a,o⟩,q⟩ := u
  obtain ⟨_,j,b,_,_,f,_⟩ := o (stripe B) (stripe_le B)
  exact f (readout_le q ⟨i,a,rfl⟩ ⟨j,b,rfl⟩ ((l i x).trans (join_l _ _))
    ((l j _).trans (join_r _ _)))

/-- This argument is internal to the model. It uses no external Borel
inverse and no assumption about uniformly computable transport. -/
theorem recover_base (ad : AD M) (h : Rows B k F D) (v : Numbered k F) :
    AE (Covers B k F) :=
  (h.dichotomy ad).resolve_right (no_failed_mask ad h v)

theorem numbered_section (ad : AD M) (v : Numbered k F) (rev : Bool) :
    AE (fun u => Numbered k (Labels.cut F rev u)) := by
  obtain ⟨L₀,d,a,h⟩ := v
  have t : Region M (fun x => ∀ i, i < k → ∃ n, L₀ i n x) := by
    intro Γ A x u
    apply IU823FO.D.allN
    let i := Num.norm (V.last A)
    apply IU823FO.D.imp (i.lt (Num.const k))
    apply IU823FO.D.exN
    exact d i.up (Num.norm (V.last A.up)) u.up.up
  apply (fubini_out rev ad t a).mono
  intro u l
  refine ⟨fun i n x => L₀ i n (weave rev u x),
    fun i n x => d i n (weaveD rev (RV.const u) x),l,?_⟩
  intro i b n x y p q e
  have r := h i b n _ _ p q e
  cases rev
  · have g := congrArg sndTape r
    change sndTape (join u x) = sndTape (join u y) at g
    rwa [snd_join,snd_join] at g
  have g := congrArg fstTape r
  change fstTape (join x u) = fstTape (join y u) at g
  rwa [fst_join,fst_join] at g

theorem recover_input (ad : AD M) (h : Rows B k F D) (v : Numbered k F) :
    AE (Dominates B k F) :=
  h.of_sections ad fun rev =>
    ((h.sections ad rev).both (numbered_section ad v rev)).mono fun _ e =>
      recover_base ad e.1 e.2

end MaskRead

end Directed
