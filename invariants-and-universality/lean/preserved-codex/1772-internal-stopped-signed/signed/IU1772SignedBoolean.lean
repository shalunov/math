import IU1772SignedNames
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

/-! Computation of regular-open tests inside the prefix. The operation
negates a predicate by excluding all stronger witnesses. It works on the
actual preorder and does not require an external Boolean completion. -/
def No (C O p : ZFSet.{u}) (φ : ZFSet.{u} → Prop) :=
  ∀ q ∈ C, pair q p ∈ O → ¬ φ q
def Hit (C O F a p : ZFSet.{u}) :=
  ∃ q ∈ C, pair p q ∈ O ∧ pair a q ∈ F
def Neg (C O F a p : ZFSet.{u}) := No C O p (Hit C O F a)
def Yes (C O F a p : ZFSet.{u}) := No C O p (Neg C O F a)
def Entails (C O F a H b p : ZFSet.{u}) :=
  No C O p fun q => Hit C O F a q ∧ Neg C O H b q
def Agree (C O F a H b p : ZFSet.{u}) :=
  Entails C O F a H b p ∧ Entails C O H b F a p

section
variable {A : Type (u+1)} {ctx : Env M A} {s l m d h r' v' : A → ZFSet.{u}} (W : Space M)
include W

def noTest (hc : Slot ctx s) (ho : Slot ctx l) (hp : Slot ctx m)
    (φ : A → ZFSet.{u} → Prop) (hφ : Test ctx.more (fun z => φ z.2 z.1)) :
    Test ctx (fun w => No (s w) (l w) (m w) (φ w)) :=
  Test.every W hc ((Test.edge W Slot.new hp.up ho.up).imp hφ.not)

def hitTest (hc : Slot ctx s) (ho : Slot ctx l) (hf : Slot ctx d)
    (ha : Slot ctx h) (hp : Slot ctx m) :
    Test ctx (fun w => Hit (s w) (l w) (d w) (h w) (m w)) :=
  Test.someIn W hc ((Test.edge W hp.up Slot.new ho.up).and (Test.edge W ha.up Slot.new hf.up))

def negTest (hc : Slot ctx s) (ho : Slot ctx l) (hf : Slot ctx d)
    (ha : Slot ctx h) (hp : Slot ctx m) :
    Test ctx (fun w => Neg (s w) (l w) (d w) (h w) (m w)) :=
  noTest W hc ho hp (fun w => Hit (s w) (l w) (d w) (h w))
    (hitTest W hc.up ho.up hf.up ha.up Slot.new)

def yesTest (hc : Slot ctx s) (ho : Slot ctx l) (hf : Slot ctx d)
    (ha : Slot ctx h) (hp : Slot ctx m) :
    Test ctx (fun w => Yes (s w) (l w) (d w) (h w) (m w)) :=
  noTest W hc ho hp (fun w => Neg (s w) (l w) (d w) (h w))
    (negTest W hc.up ho.up hf.up ha.up Slot.new)

def entailsTest (hc : Slot ctx s) (ho : Slot ctx l) (hf : Slot ctx d)
    (ha : Slot ctx h) (hg : Slot ctx r') (hb : Slot ctx v') (hp : Slot ctx m) :
    Test ctx (fun w => Entails (s w) (l w) (d w) (h w) (r' w) (v' w) (m w)) :=
  noTest W hc ho hp (fun w q => Hit (s w) (l w) (d w) (h w) q ∧ Neg (s w) (l w) (r' w) (v' w) q)
    ((hitTest W hc.up ho.up hf.up ha.up Slot.new).and (negTest W hc.up ho.up hg.up hb.up Slot.new))

def agreeTest (hc : Slot ctx s) (ho : Slot ctx l) (hf : Slot ctx d)
    (ha : Slot ctx h) (hg : Slot ctx r') (hb : Slot ctx v') (hp : Slot ctx m) :
    Test ctx (fun w => Agree (s w) (l w) (d w) (h w) (r' w) (v' w) (m w)) :=
  (entailsTest W hc ho hf ha hg hb hp).and (entailsTest W hc ho hg hb hf ha hp)
end

variable {P : InternalForcing M} {G : Set P.Conditions}
local notation "C₀" => P.carrier
local notation "O₀" => P.orderCode

theorem no_mono {φ : ZFSet.{u} → Prop} {s t : P.Conditions} (le : P.le s t)
    (h : No C₀ O₀ t.val φ) : No C₀ O₀ s.val φ :=
  fun q hq k => h q hq (P.trans (p := ⟨q,hq⟩) (q := s) (r := t) k le)

theorem hit_mono {s t : P.Conditions} (le : P.le s t) (h : Hit C₀ O₀ F a t.val) :
    Hit C₀ O₀ F a s.val := by
  obtain ⟨q,hq,k,e⟩ := h
  exact ⟨q,hq,P.trans (p := s) (q := t) (r := ⟨q,hq⟩) le k,e⟩

theorem agree_mono {s t : P.Conditions} (le : P.le s t)
    (h : Agree C₀ O₀ F a H b t.val) : Agree C₀ O₀ F a H b s.val :=
  ⟨no_mono le h.1,no_mono le h.2⟩

theorem pos_yes {p : P.Conditions} (h : pair a p.val ∈ F) : Yes C₀ O₀ F a p.val :=
  fun q hq k v => v q hq (P.refl ⟨q,hq⟩) ⟨p.val,p.property,k,h⟩

theorem yes_agree {p : P.Conditions} (h : Yes C₀ O₀ F a p.val) (k : Yes C₀ O₀ H b p.val) :
    Agree C₀ O₀ F a H b p.val :=
  ⟨fun _ hq le e => k _ hq le e.2,fun _ hq le e => h _ hq le e.2⟩

theorem neg_agree {p : P.Conditions} (h : Neg C₀ O₀ F a p.val) (k : Neg C₀ O₀ H b p.val) :
    Agree C₀ O₀ F a H b p.val :=
  ⟨fun _ hq le e => h _ hq le e.1,fun _ hq le e => k _ hq le e.1⟩

variable (W : Space M) (hG : Generic P G)
include hG

theorem hit_read : (∃ p ∈ G, Hit C₀ O₀ F a p.val) ↔ ∃ p ∈ G, pair a p.val ∈ F := by
  constructor
  · rintro ⟨p,hp,q,hq,le,k⟩
    exact ⟨⟨q,hq⟩,hG.upward hp le,k⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,_,p.property,P.refl p,h⟩

include W in
theorem neg_read (hf : F ∈ M) (ha : a ∈ M) :
    (∃ p ∈ G, Neg C₀ O₀ F a p.val) ↔ ¬ ∃ p ∈ G, pair a p.val ∈ F := by
  constructor
  · rintro ⟨p,hp,k⟩ ⟨q,hq,l⟩
    obtain ⟨r,_,rp,rq⟩ := hG.directed hp hq
    exact k _ r.property rp ⟨_,q.property,rq,l⟩
  · intro h
    have v := ((two hf ha).cons P.order_mem).cons P.carrier_mem
    obtain ⟨D,hd,k⟩ := select W P.carrier_mem v
      ((hitTest W (parameter v 0) (parameter v 1) (parameter v 2) (parameter v 3) input).or
       (negTest W (parameter v 0) (parameter v 1) (parameter v 2) (parameter v 3) input))
    have e (p : P.Conditions) : p.val ∈ D ↔ Hit C₀ O₀ F a p.val ∨ Neg C₀ O₀ F a p.val :=
      (k _).trans (and_iff_right p.property)
    have dense (p : P.Conditions) : ∃ q, P.le q p ∧ q.val ∈ D := by
      by_cases u : Neg C₀ O₀ F a p.val
      · exact ⟨p,P.refl p,(e p).mpr (.inr u)⟩
      · unfold Neg No at u
        push Not at u
        obtain ⟨q,hq,l,m⟩ := u
        exact ⟨⟨q,hq⟩,l,(e ⟨q,hq⟩).mpr (.inl m)⟩
    obtain ⟨p,hp,z⟩ := hG.meets hd (fun _ u => ((k _).mp u).1) dense
    exact ⟨p,hp,((e p).mp z).resolve_left fun m => h ((hit_read hG).mp ⟨p,hp,m⟩)⟩

include W in
theorem yes_read (hf : F ∈ M) (ha : a ∈ M) :
    (∃ p ∈ G, Yes C₀ O₀ F a p.val) ↔ ∃ p ∈ G, pair a p.val ∈ F := by
  constructor
  · rintro ⟨p,hp,k⟩
    by_contra h
    obtain ⟨q,hq,l⟩ := (neg_read W hG hf ha).mpr h
    obtain ⟨r,_,rp,rq⟩ := hG.directed hp hq
    exact k _ r.property rp (no_mono rq l)
  · rintro ⟨p,hp,k⟩
    exact ⟨p,hp,pos_yes (P := P) (p := p) k⟩

include W in
theorem agree_read (hf : F ∈ M) (ha : a ∈ M) (hh : H ∈ M) (hb : b ∈ M) :
    (∃ p ∈ G, Agree C₀ O₀ F a H b p.val) ↔
      ((∃ p ∈ G, pair a p.val ∈ F) ↔ ∃ p ∈ G, pair b p.val ∈ H) := by
  constructor
  · rintro ⟨p,hp,h,k⟩
    have go {U V x y : ZFSet.{u}} (hv : V ∈ M) (hy : y ∈ M)
        (d : Entails C₀ O₀ U x V y p.val) (u : ∃ r ∈ G, pair x r.val ∈ U) :
        ∃ r ∈ G, pair y r.val ∈ V := by
      by_contra z
      obtain ⟨r,hr,w⟩ := (neg_read W hG hv hy).mpr z
      obtain ⟨q,hq,e⟩ := (hit_read hG).mpr u
      obtain ⟨s,hs,sr,sq⟩ := hG.directed hr hq
      obtain ⟨t,_,ts,tp⟩ := hG.directed hs hp
      exact d _ t.property tp ⟨hit_mono ts (hit_mono sq e),no_mono ts (no_mono sr w)⟩
    exact ⟨go hh hb h,go hf ha k⟩
  · intro k
    by_cases l : ∃ p ∈ G, pair a p.val ∈ F
    · obtain ⟨p,hp,u⟩ := (yes_read W hG hf ha).mpr l
      obtain ⟨q,hq,v⟩ := (yes_read W hG hh hb).mpr (k.mp l)
      obtain ⟨r,hr,rp,rq⟩ := hG.directed hp hq
      exact ⟨r,hr,yes_agree (P := P) (p := r) (no_mono rp u) (no_mono rq v)⟩
    · obtain ⟨p,hp,u⟩ := (neg_read W hG hf ha).mpr l
      obtain ⟨q,hq,v⟩ := (neg_read W hG hh hb).mpr (mt k.mpr l)
      obtain ⟨r,hr,rp,rq⟩ := hG.directed hp hq
      exact ⟨r,hr,neg_agree (P := P) (p := r) (no_mono rp u) (no_mono rq v)⟩

end MixedBV.Ground.Relative.Native.Signed
end
