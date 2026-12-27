import IU1772CoveragePlant
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! Decide the two signs on the earlier order. The actual neighbours
to plant form a ground subset obtained by Separation. -/

def neighbours (C O F t j x p f a : ZFSet.{u}) :=
  ZFSet.sep (fun w => ∃ y ∈ t, pair j (image y w) ∈ f ∧ Hit C O F (pair x y) p) a

theorem neighbours_iff :
    w ∈ neighbours C O F t j x p f a ↔ w ∈ a ∧
      ∃ y ∈ t, pair j (image y w) ∈ f ∧ Hit C O F (pair x y) p := mem_sep

theorem neighbours_mem (W : Space M) (hc : C ∈ M) (ho : O ∈ M) (hF : F ∈ M)
    (ht : t ∈ M) (hj : j ∈ M) (hx : x ∈ M) (hp : p ∈ M) (hf : f ∈ M) (ha : a ∈ M) :
    neighbours C O F t j x p f a ∈ M := by
  have v := ((((((two hp hf).cons hx).cons hj).cons ht).cons hF).cons ho).cons hc
  refine sep_mem W ha v (fun w => ∃ y ∈ t, pair j (image y w) ∈ f ∧ Hit C O F (pair x y) p) ((Test.someIn W (parameter v 3)
    (((Test.pairIs W Slot.new.up input.up.up Slot.new).and
      (Test.edge W (parameter v 4).up.up Slot.new (parameter v 7).up.up)).ex.and
      ((Test.pairIs W (parameter v 5).up.up Slot.new.up Slot.new).and
        (hitTest W (parameter v 0).up.up (parameter v 1).up.up
          (parameter v 2).up.up Slot.new (parameter v 6).up.up)).ex)).iff_of ?_)
  intro w hw
  constructor
  · rintro ⟨y,hy,⟨b,_,e,k⟩,c,_,l,r⟩
    dsimp only at e l k r
    subst b c
    exact ⟨y,hy,k,r⟩
  · rintro ⟨y,hy,k,r⟩
    have m := W.down ht hy
    exact ⟨y,hy,⟨_,W.pairing m hw,rfl,k⟩,_,W.pairing hx m,rfl,r⟩

def Decided (C O F b p : ZFSet.{u}) := Hit C O F b p ∨ Neg C O F b p
def Decides (C O F t j x p f : ZFSet.{u}) :=
  ∀ y ∈ t, ∀ w ∈ t, pair j (image y w) ∈ f → Decided C O F (pair x y) p

theorem decide_one (P : InternalForcing M) (p : P.Conditions) (F a : ZFSet.{u}) :
    ∃ q, P.le q p ∧ Decided P.carrier P.orderCode F a q.val := by
  by_cases h : Neg P.carrier P.orderCode F a p.val
  · exact ⟨p,P.refl p,.inr h⟩
  unfold Neg No at h
  push Not at h
  obtain ⟨q,hq,l,e⟩ := h
  exact ⟨⟨q,hq⟩,l,.inl e⟩

theorem decided_mono {s r : P.Conditions} (le : P.le s r)
    (h : Decided P.carrier P.orderCode F a r.val) :
    Decided P.carrier P.orderCode F a s.val := h.imp (hit_mono le) (no_mono le)

theorem hit_yes {s : P.Conditions} (h : Hit P.carrier P.orderCode F a s.val) :
    Yes P.carrier P.orderCode F a s.val :=
  fun q hq le k => k _ hq (P.refl ⟨q,hq⟩) (hit_mono (P := P) (s := ⟨q,hq⟩) (t := s) le h)

theorem sign_read (W : Space M) (ht : t ∈ M)
    (legal : Legal C O M U F H t j p f)
    (hy : y ∈ t) (hw : w ∈ t) (ha : w ∈ a) (old : pair j (image y w) ∈ f) :
    w ∈ neighbours C O F t j x p f a ↔ Hit C O F (pair x y) p := by
  refine neighbours_iff.trans ⟨?_,fun h => ⟨ha,_,hy,old,h⟩⟩
  rintro ⟨_,v,hv,k,l⟩
  have c := (legal _ (shapes.mpr (.inl ⟨v,hv,w,hw,rfl⟩)) k).2 _
    (shapes.mpr (.inl ⟨y,hy,w,hw,rfl⟩)) old
  have e := ((two_images W ht hv hy hw hw).mp c).1.mpr rfl
  exact e ▸ l

theorem request_sym (W : Space M) (ht : t ∈ M) (hx : x ∈ t) (hy : y ∈ t)
    (hp : p ∈ C) :
    pair (pair x y) p ∈ request M t C K ↔ pair (pair y x) p ∈ request M t C K :=
  (guest_bit W ht hx hy hp).trans (bit_sym.trans (guest_bit W ht hy hx hp).symm)

theorem hit_sym (W : Space M) (ht : t ∈ M) (hx : x ∈ t) (hy : y ∈ t) :
    Hit C O (request M t C K) (pair x y) p ↔
    Hit C O (request M t C K) (pair y x) p :=
  exists_congr fun _ => and_congr_right fun h =>
    and_congr_right fun _ => request_sym W ht hx hy h

end MixedBV.Ground.Relative.Native.Signed
end
