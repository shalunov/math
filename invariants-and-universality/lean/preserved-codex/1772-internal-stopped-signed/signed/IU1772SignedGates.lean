import IU1772SignedMatrix
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}

/-! The exact two signed tests on a prefix. W is the table of window
events, F the normalized guest table and H the first-graph table. -/

def One (M C O W t p a : ZFSet.{u}) :=
  split M a fun x z => x = t ∨ (x ∈ z ∧ Yes C O W a p)

def Two (M C O F H t p a b : ZFSet.{u}) :=
  ComparePairs M a b fun x z y w =>
    ((x = t ∧ y ≠ t) ∨ (y = t ∧ x ≠ t) → z ≠ w) ∧
    (x ≠ t → y ≠ t → (x = y ↔ z = w) ∧ Agree C O F (pair x y) H (pair z w) p)

section
variable {A : Type (u+1)} {ctx : Env M A}
  {s l m d h j' v' u' w' : A → ZFSet.{u}} (W : Space M)
include W

def agreePairTest (hc : Slot ctx s) (ho : Slot ctx l) (hf : Slot ctx d)
    (hh : Slot ctx h) (hp : Slot ctx m) (hx : Slot ctx j') (hz : Slot ctx v')
    (hy : Slot ctx u') (hw : Slot ctx w') :
    Test ctx (fun v => Agree (s v) (l v) (d v) (pair (j' v) (u' v))
      (h v) (pair (v' v) (w' v)) (m v)) := by
  apply ((Test.pairIs W hx.up.up hy.up.up Slot.new.up).and
    ((Test.pairIs W hz.up.up hw.up.up Slot.new).and
      (agreeTest W hc.up.up ho.up.up hf.up.up Slot.new.up hh.up.up Slot.new hp.up.up))).ex.ex.iff_of
  intro v hv
  constructor
  · rintro ⟨a,_,b,_,ha,hb,k⟩
    dsimp only at ha hb k
    subst a b
    exact k
  · exact fun k => ⟨_,W.pairing (hx.inside hv) (hy.inside hv),
      _,W.pairing (hz.inside hv) (hw.inside hv),rfl,rfl,k⟩

def oneTest (hc : Slot ctx s) (ho : Slot ctx l) (hu : Slot ctx d)
    (ht : Slot ctx h) (hp : Slot ctx m) (ha : Slot ctx v') :
    Test ctx (fun v => One M (s v) (l v) (d v) (h v) (m v) (v' v)) :=
  splitTest W ha (fun v x z => x = h v ∨ x ∈ z ∧ Yes (s v) (l v) (d v) (v' v) (m v))
    ((Test.eq Slot.new.up ht.up.up).or ((Test.mem Slot.new.up Slot.new).and
      (yesTest W hc.up.up ho.up.up hu.up.up ha.up.up hp.up.up)))

def twoTest (hc : Slot ctx s) (ho : Slot ctx l) (hf : Slot ctx d)
    (hh : Slot ctx h) (ht : Slot ctx j') (hp : Slot ctx m) (ha : Slot ctx v') (hb : Slot ctx u') :
    Test ctx (fun v => Two M (s v) (l v) (d v) (h v) (j' v) (m v) (v' v) (u' v)) := by
  have X := Test.eq Slot.new.up.up.up ht.up.up.up.up
  have Y := Test.eq Slot.new.up ht.up.up.up.up
  have Z := Test.eq (c := ctx.more.more.more.more) Slot.new.up.up Slot.new
  exact cmpTest W ha hb (fun v x z y w =>
    ((x = j' v ∧ y ≠ j' v) ∨ (y = j' v ∧ x ≠ j' v) → z ≠ w) ∧
    (x ≠ j' v → y ≠ j' v → (x = y ↔ z = w) ∧
      Agree (s v) (l v) (d v) (pair x y) (h v) (pair z w) (m v)))
    ((((X.and Y.not).or (Y.and X.not)).imp Z.not).and
      (X.not.imp (Y.not.imp (((Test.eq Slot.new.up.up.up Slot.new.up).iff Z).and
        (agreePairTest W hc.up.up.up.up ho.up.up.up.up hf.up.up.up.up hh.up.up.up.up
          hp.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new)))))

end

variable {P : InternalForcing M} {G : Set P.Conditions} {U : ZFSet.{u}}
local notation "C₀" => P.carrier
local notation "O₀" => P.orderCode

theorem one_mono {s r : P.Conditions} (l : P.le s r) (h : One M C₀ O₀ U t r.val a) :
    One M C₀ O₀ U t s.val a := by
  obtain ⟨x,hx,z,hz,e,k⟩ := h
  exact ⟨x,hx,z,hz,e,k.imp_right fun j => ⟨j.1,no_mono l j.2⟩⟩

theorem two_mono {s r : P.Conditions} (l : P.le s r)
    (h : Two M C₀ O₀ F H t r.val a b) : Two M C₀ O₀ F H t s.val a b := by
  obtain ⟨x,hx,z,hz,e,y,hy,w,hw,k,j,m⟩ := h
  exact ⟨x,hx,z,hz,e,y,hy,w,hw,k,j,fun f g => ⟨(m f g).1,agree_mono l (m f g).2⟩⟩

theorem ne_tag (hx : x ∈ t) : x ≠ t := by
  rintro rfl
  exact mem_asymm hx hx

theorem outside_ok (ht : t ∈ M) (hz : z ∈ M) :
    One M C O U t p (outside t z) :=
  split_iff.mpr ⟨ht,hz,.inl rfl⟩

theorem outside_pair (ht : t ∈ M) (hz : z ∈ M) (hw : w ∈ M) :
    Two M C O F H t p (outside t z) (outside t w) :=
  (cmp_iff ht hz ht hw).mpr ⟨by simp,by simp⟩

variable (W : Space M) (ht : t ∈ M) (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ t) (hw : w ∈ t)
include W ht hx hz

theorem image_iff : One M C O U t p (image x z) ↔ x ∈ z ∧ Yes C O U (image x z) p :=
  split_iff.trans ((and_iff_right (W.down ht hx)).trans
    ((and_iff_right (W.down ht hz)).trans (or_iff_right (ne_tag hx))))

include hw in
theorem mixed_iff :
    (Two M C O F H t p (image x z) (outside t w) ↔ z ≠ w) ∧
    (Two M C O F H t p (outside t w) (image x z) ↔ z ≠ w) := by
  have m := W.down ht hx
  have v := W.down ht hz
  have l := W.down ht hw
  unfold Two image outside
  rw [cmp_iff m v ht l,cmp_iff ht l m v]
  simp [ne_tag hx,ne_comm]

include hy hw in
theorem two_images :
    Two M C O F H t p (image x z) (image y w) ↔
      (x = y ↔ z = w) ∧ Agree C O F (pair x y) H (pair z w) p := by
  unfold Two image
  rw [cmp_iff (W.down ht hx) (W.down ht hz) (W.down ht hy) (W.down ht hw)]
  simp [ne_tag hx,ne_tag hy]

theorem image_read (hG : Generic P G) (hu : U ∈ M) {Z : Code P} (r : ReadsTable P U Z) :
    (∃ p ∈ G, One M C₀ O₀ U t p.val (image x z)) ↔ x ∈ z ∧ pair x z ∈ Z.get G := by
  rw [r hG,← yes_read W hG hu (W.pairing (W.down ht hx) (W.down ht hz))]
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨((image_iff W ht hx hz).mp h).1,p,hp,((image_iff W ht hx hz).mp h).2⟩
  · rintro ⟨l,p,hp,h⟩
    exact ⟨p,hp,(image_iff W ht hx hz).mpr ⟨l,h⟩⟩

include hy hw in
theorem pair_read (hG : Generic P G) (hf : F ∈ M) (hh : H ∈ M)
    {R Z : Code P} (r : ReadsTable P F R) (k : ReadsTable P H Z) :
    (∃ p ∈ G, Two M C₀ O₀ F H t p.val (image x z) (image y w)) ↔
      (x = y ↔ z = w) ∧ (pair x y ∈ R.get G ↔ pair z w ∈ Z.get G) := by
  rw [r hG,k hG,← agree_read W hG hf (W.pairing (W.down ht hx) (W.down ht hy))
    hh (W.pairing (W.down ht hz) (W.down ht hw))]
  constructor
  · rintro ⟨p,hp,h⟩
    have l := (two_images W ht hx hy hz hw).mp h
    exact ⟨l.1,p,hp,l.2⟩
  · rintro ⟨e,p,hp,h⟩
    exact ⟨p,hp,(two_images W ht hx hy hz hw).mpr ⟨e,h⟩⟩

end MixedBV.Ground.Relative.Native.Signed
end
