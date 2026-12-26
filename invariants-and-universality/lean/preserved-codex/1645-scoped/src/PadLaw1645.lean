import PadGroup1645

/-! §16.4.5. Transport all of the laws of uni:main and uni:small.
An element of the derived subgroup can have different word witnesses
on different pieces. Transport each finite word only where it holds. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.Pad
open Cardinal IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}
variable {d : Pad B a κ} {p q : B} {G : GroupName B a} {x y : Val B κ} {u v : Val B a}

theorem Tracks.comm (hx : d.Tracks G q x u) (hy : d.Tracks G q y v)
    (hg : G.Laws p) (h : q ≤ p) : d.Tracks G q ((d.group p G).comm x y) (G.comm u v) :=
  ((hx.mul hy hg h).mul (hx.inv hg h) hg h).mul (hy.inv hg h) hg h

theorem Tracks.power (hx : d.Tracks G q x u) (hg : G.Laws p) (h : q ≤ p) (n : ℕ) :
    d.Tracks G q ((d.group p G).power x n) (G.power u n) := by
  induction n with
  | zero => exact d.trackUnit hg h
  | succ _ ih => exact ih.mul hx hg h

theorem Tracks.compareCut (hx : d.Tracks G q x u) (hy : d.Tracks G q y v) :
    q ⊓ u.agree v ≤ x.agree y := by
  have ht := Test.congr_le (hx.eq.trans_eq (Index.agree_symm _ _))
    (hy.eq.trans_eq (Index.agree_symm _ _))
  rwa [d.E_agree] at ht

variable (d)

theorem trackWord (hg : G.Laws p) (h : q ≤ p) (l : List (Val B κ × Val B κ))
    (hl : ∀ z ∈ l, (d.group p G).has q z.1 ∧ (d.group p G).has q z.2) :
    d.Tracks G q ((d.group p G).word l) (G.word (l.map fun z => (d.D z.1,d.D z.2))) := by
  induction l with
  | nil => exact d.trackUnit hg h
  | cons z l ih =>
    obtain ⟨hx,hy⟩ := hl z List.mem_cons_self
    have ht := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
    exact ((d.track h hx).comm (d.track h hy) hg h).mul ht hg h

theorem derived_on (hg : G.Laws p) (hx : (d.group p G).derived q x) :
    G.derived (q ⊓ p) (d.D x) := by
  refine ⟨(d.track_on hx.1).mem,fun t ht ht' => ?_⟩
  obtain ⟨s,hs,hs',l,hl,hw⟩ := hx.2 t (ht.trans inf_le_left) ht'
  have hsp := hs.trans (ht.trans inf_le_right)
  refine ⟨s,hs,hs',l.map (fun z => (d.D z.1,d.D z.2)),?_,?_⟩
  · intro z hz
    obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hz
    exact ⟨d.on_has hsp (hl w hw').1,d.on_has hsp (hl w hw').2⟩
  · have hword := d.trackWord hg hsp l hl
    exact Test.trans (hw.trans (d.D_agree _ _)) hword.decode

theorem group_two (hg : G.Laws p) (ht : G.classTwo p) : (d.group p G).classTwo ⊤ := by
  intro q _ x y z hx hy hz
  have tx := d.track_on hx
  have ty := d.track_on hy
  have tz := d.track_on hz
  have tc := tx.comm ty hg inf_le_right
  exact split p ((tc.mul tz hg inf_le_right).compare (tz.mul tc hg inf_le_right)
    (ht _ inf_le_right _ _ _ tx.mem ty.mem tz.mem))
    (Test.trans (d.mul_off G inf_le_right _ _)
      ((d.mul_off G inf_le_right _ _).trans_eq (Index.agree_symm _ _)))

theorem power_off (G : GroupName B a) (h : q ≤ pᶜ) (x : Val B κ) (n : ℕ) :
    q ≤ ((d.group p G).power x n).agree (d.group p G).unit := by
  cases n with
  | zero => exact le_top.trans_eq (Index.agree_self _).symm
  | succ _ => exact d.mul_off G h _ _

theorem group_exponent (hg : G.Laws p) {n : ℕ} (he : G.exponent p n) :
    (d.group p G).exponent ⊤ n := by
  intro q _ x hx
  have tx := d.track_on hx
  exact split p ((tx.power hg inf_le_right n).compare (d.trackUnit hg inf_le_right)
    (he _ inf_le_right _ tx.mem)) (d.power_off G inf_le_right x n)

theorem group_derived (hg : G.Laws p) {n : ℕ} (he : G.derivedExponent p n) :
    (d.group p G).derivedExponent ⊤ n := by
  intro q _ x hx
  have tx := d.track_on hx.1
  exact split p ((tx.power hg inf_le_right n).compare (d.trackUnit hg inf_le_right)
    (he _ inf_le_right _ (d.derived_on hg hx))) (d.power_off G inf_le_right x n)

theorem group_small (hg : G.Laws p) (hs : G.smallDerived p) :
    (d.group p G).smallDerived ⊤ := by
  intro q _ x y hx hy
  have tx := d.track_on hx.1
  have ty := d.track_on hy.1
  apply split p
  · have hh := hs _ inf_le_right _ _ (d.derived_on hg hx) (d.derived_on hg hy)
    apply (le_inf le_rfl hh).trans
    rw [inf_sup_left,inf_sup_left]
    exact sup_le_sup (sup_le_sup (tx.compareCut (d.trackUnit hg inf_le_right))
      (ty.compareCut (d.trackUnit hg inf_le_right))) (tx.compareCut ty)
  · exact (d.agree_off hx.1).trans (le_sup_left.trans le_sup_left)

theorem group_holds (L : Law) (hg : L.holds p G) : L.holds ⊤ (d.group p G) := by
  refine ⟨d.group_laws hg.1,?_⟩
  cases L with
  | two => exact d.group_two hg.1 hg.2
  | exponent _ _ => exact ⟨d.group_two hg.1 hg.2.1,d.group_exponent hg.1 hg.2.2⟩
  | derived _ _ => exact ⟨d.group_two hg.1 hg.2.1,d.group_derived hg.1 hg.2.2⟩
  | small _ => exact ⟨d.group_small hg.1 hg.2.1,fun h => d.group_exponent hg.1 (hg.2.2 h)⟩

end IU1645.Pad
end

#print axioms IU1645.Pad.derived_on
#print axioms IU1645.Pad.group_two
#print axioms IU1645.Pad.group_exponent
#print axioms IU1645.Pad.group_derived
#print axioms IU1645.Pad.group_small
#print axioms IU1645.Pad.group_holds
