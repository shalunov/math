import Pad1645

/-! Extend a named group on a Boolean piece to the larger ordinal
carrier. On the complement use the one-element group. The same
embedding works for the abelian sorts and for each guest law. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.Pad
open Cardinal IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}
variable (d : Pad B a κ) {p q : B} {G : GroupName B a} {x y : Val B κ}

def group (p : B) (G : GroupName B a) : GroupName B κ where
  carrier x := (p ⇨ (x.agree (d.E (d.D x)) ⊓ G.carrier (d.D x))) ⊓
    (pᶜ ⇨ x.agree (d.E G.unit))
  unit := d.E G.unit
  inv x := cut p (d.E (G.inv (d.D x))) (d.E G.unit)
  mul x y := cut p (d.E (G.mul (d.D x) (d.D y))) (d.E G.unit)

private theorem rev {X : Type u} {x y : Index B X} (h : q ≤ x.agree y) :
    q ≤ y.agree x := h.trans_eq (x.agree_symm y)

private theorem refl {X : Type u} (x : Index B X) : q ≤ x.agree x :=
  le_top.trans_eq x.agree_self.symm

private theorem same {X : Type u} {x y z : Index B X} (hx : q ≤ x.agree z)
    (hy : q ≤ y.agree z) : q ≤ x.agree y := Test.trans hx (rev hy)

theorem on_has (h : q ≤ p) (hx : (d.group p G).has q x) : G.has q (d.D x) :=
  (le_inf le_rfl h).trans ((le_himp_iff.mp (hx.trans inf_le_left)).trans inf_le_right)

theorem on_agree (h : q ≤ p) (hx : (d.group p G).has q x) : q ≤ x.agree (d.E (d.D x)) :=
  (le_inf le_rfl h).trans ((le_himp_iff.mp (hx.trans inf_le_left)).trans inf_le_left)

theorem off_has (h : q ≤ pᶜ) (hx : (d.group p G).has q x) : q ≤ x.agree (d.E G.unit) :=
  (le_inf le_rfl h).trans (le_himp_iff.mp (hx.trans inf_le_right))

theorem embed_has (h : q ≤ p) {z : Val B a} (hz : G.has q z) : (d.group p G).has q (d.E z) := by
  refine le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
  · rw [d.ED]
    exact le_inf (refl _) (inf_le_left.trans hz)
  · exact ((inf_le_inf_right _ h).trans inf_compl_eq_bot.le).trans bot_le

theorem mul_on (G : GroupName B a) (h : q ≤ p) (x y : Val B κ) :
    q ≤ ((d.group p G).mul x y).agree (d.E (G.mul (d.D x) (d.D y))) :=
  h.trans (cut_on _ _ _)

theorem mul_off (G : GroupName B a) (h : q ≤ pᶜ) (x y : Val B κ) :
    q ≤ ((d.group p G).mul x y).agree (d.E G.unit) :=
  h.trans (cut_off _ _ _)

theorem group_embeds (p : B) (G : GroupName B a) :
    G.embedsBy (d.group p G) p d.E := by
  refine ⟨fun _ h _ hx => d.embed_has h hx,fun _ _ x y _ _ => ?_,fun _ h x y _ _ => ?_,refl _⟩
  · rw [d.E_agree]
  · have ht := d.mul_on G h (d.E x) (d.E y)
    rw [d.ED,d.ED] at ht
    exact rev ht

/-- A term on the larger carrier agrees locally with the image of a
well-typed term of the guest. -/
structure Tracks (G : GroupName B a) (q : B) (x : Val B κ) (u : Val B a) : Prop where
  mem : G.has q u
  eq : q ≤ x.agree (d.E u)

variable {d} {u v : Val B a}

theorem Tracks.decode (hx : d.Tracks G q x u) : q ≤ (d.D x).agree u := by
  have h := hx.eq.trans (d.D_agree _ _)
  rwa [d.ED] at h

theorem Tracks.compare (hx : d.Tracks G q x u) (hy : d.Tracks G q y v)
    (he : q ≤ u.agree v) : q ≤ x.agree y :=
  Test.trans hx.eq (Test.trans (he.trans_eq (d.E_agree _ _).symm) (rev hy.eq))

theorem Tracks.mul (hx : d.Tracks G q x u) (hy : d.Tracks G q y v)
    (hg : G.Laws p) (h : q ≤ p) : d.Tracks G q ((d.group p G).mul x y) (G.mul u v) :=
  ⟨hg.mul_mem _ h _ _ hx.mem hy.mem,Test.trans (d.mul_on G h x y)
    (rev ((hg.mul_congr _ h _ _ _ _ hx.mem hy.mem (rev hx.decode) (rev hy.decode)).trans_eq
      (d.E_agree _ _).symm))⟩

theorem Tracks.inv (hx : d.Tracks G q x u) (hg : G.Laws p) (h : q ≤ p) :
    d.Tracks G q ((d.group p G).inv x) (G.inv u) :=
  ⟨hg.inv_mem _ h _ hx.mem,Test.trans (h.trans (cut_on _ _ _))
    (rev ((hg.inv_congr _ h _ _ hx.mem (rev hx.decode)).trans_eq (d.E_agree _ _).symm))⟩

variable (d)

theorem track (h : q ≤ p) (hx : (d.group p G).has q x) :
    d.Tracks G q x (d.D x) := ⟨d.on_has h hx,d.on_agree h hx⟩

theorem trackUnit (hg : G.Laws p) (h : q ≤ p) :
    d.Tracks G q (d.group p G).unit G.unit := ⟨h.trans hg.unit_mem,refl _⟩

theorem global_has (hg : G.Laws p) (hx : d.Tracks G (q ⊓ p) x u)
    (ho : q ⊓ pᶜ ≤ x.agree (d.E G.unit)) : (d.group p G).has q x := by
  refine le_inf (le_himp_iff.mpr (le_inf ?_ ?_)) (le_himp_iff.mpr ho)
  · exact Test.trans hx.eq ((rev hx.decode).trans_eq (d.E_agree _ _).symm)
  · exact hg.ext _ inf_le_right _ _ hx.mem (rev hx.decode)

theorem track_on (hx : (d.group p G).has q x) : d.Tracks G (q ⊓ p) x (d.D x) :=
  d.track inf_le_right (inf_le_left.trans hx)

theorem agree_off (hx : (d.group p G).has q x) : q ⊓ pᶜ ≤ x.agree (d.E G.unit) :=
  d.off_has inf_le_right (inf_le_left.trans hx)

theorem group_laws (hg : G.Laws p) : (d.group p G).Laws ⊤ where
  ext := by
    intro q _ x y hx he
    have ht := d.track_on hx
    exact d.global_has hg ⟨ht.mem,Test.trans (rev (inf_le_left.trans he)) ht.eq⟩
      (Test.trans (rev (inf_le_left.trans he)) (d.agree_off hx))
  unit_mem := d.global_has hg (d.trackUnit hg inf_le_right) (refl _)
  inv_mem := fun _ _ _ hx => d.global_has hg ((d.track_on hx).inv hg inf_le_right)
    (inf_le_right.trans (cut_off _ _ _))
  mul_mem := fun _ _ _ _ hx hy => d.global_has hg
    ((d.track_on hx).mul (d.track_on hy) hg inf_le_right) (d.mul_off G inf_le_right _ _)
  inv_congr := by
    intro q _ x y hx he
    apply split p
    · exact Test.trans (inf_le_right.trans (cut_on _ _ _))
        (Test.trans ((hg.inv_congr _ inf_le_right _ _ (d.track_on hx).mem
          (inf_le_left.trans (he.trans (d.D_agree _ _)))).trans_eq (d.E_agree _ _).symm)
          (rev (inf_le_right.trans (cut_on _ _ _))))
    · exact same (inf_le_right.trans (cut_off _ _ _)) (inf_le_right.trans (cut_off _ _ _))
  mul_congr := by
    intro q _ x y z t hx hy hxz hyt
    apply split p
    · exact Test.trans (d.mul_on G inf_le_right x y)
        (Test.trans ((hg.mul_congr _ inf_le_right _ _ _ _ (d.track_on hx).mem (d.track_on hy).mem
          (inf_le_left.trans (hxz.trans (d.D_agree _ _))) (inf_le_left.trans (hyt.trans
            (d.D_agree _ _)))).trans_eq (d.E_agree _ _).symm) (rev (d.mul_on G inf_le_right z t)))
    · exact same (d.mul_off G inf_le_right _ _) (d.mul_off G inf_le_right _ _)
  assoc := by
    intro q _ x y z hx hy hz
    have tx := d.track_on hx
    have ty := d.track_on hy
    have tz := d.track_on hz
    exact split p (((tx.mul ty hg inf_le_right).mul tz hg inf_le_right).compare
      (tx.mul (ty.mul tz hg inf_le_right) hg inf_le_right)
      (hg.assoc _ inf_le_right _ _ _ tx.mem ty.mem tz.mem))
      (same (d.mul_off G inf_le_right _ _) (d.mul_off G inf_le_right _ _))
  left := by
    intro q _ x hx
    have tx := d.track_on hx
    exact split p (((d.trackUnit hg inf_le_right).mul tx hg inf_le_right).compare tx
      (hg.left _ inf_le_right _ tx.mem)) (same (d.mul_off G inf_le_right _ _) (d.agree_off hx))
  right := by
    intro q _ x hx
    have tx := d.track_on hx
    exact split p ((tx.mul (d.trackUnit hg inf_le_right) hg inf_le_right).compare tx
      (hg.right _ inf_le_right _ tx.mem)) (same (d.mul_off G inf_le_right _ _) (d.agree_off hx))
  inverse := by
    intro q _ x hx
    have tx := d.track_on hx
    exact split p (((tx.inv hg inf_le_right).mul tx hg inf_le_right).compare
      (d.trackUnit hg inf_le_right) (hg.inverse _ inf_le_right _ tx.mem))
      (d.mul_off G inf_le_right _ _)

theorem group_abelian (hg : G.abelian p) : (d.group p G).abelian ⊤ := by
  refine ⟨d.group_laws hg.1,fun q _ x y hx hy => ?_⟩
  have tx := d.track_on hx
  have ty := d.track_on hy
  exact split p ((tx.mul ty hg.1 inf_le_right).compare (ty.mul tx hg.1 inf_le_right)
    (hg.2 _ inf_le_right _ _ tx.mem ty.mem))
    (same (d.mul_off G inf_le_right _ _) (d.mul_off G inf_le_right _ _))

end IU1645.Pad
end

#print axioms IU1645.Pad.group_embeds
#print axioms IU1645.Pad.group_laws
#print axioms IU1645.Pad.group_abelian
