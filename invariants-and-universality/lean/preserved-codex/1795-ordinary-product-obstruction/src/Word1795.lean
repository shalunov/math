import HostStream1795

/-! Each input is an actual function on the ordered position keys.
The fold is right-associated, including for noncommutative hosts. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}
variable {h a b t s i j w r : A → S.{u}} 
namespace Hosts
variable (H : Hosts V) (C : Coding V O K Rl)
  {L : List S.{u}} {host arg key seq token argSlot time value : S.{u}}

def atSlot (host key seq token arg argSlot time value : S.{u}) :=
  ∃ l ∈ K, pairSet argSlot l ∈ arg ∧ ∃ t ∈ C.streams, C.label token t l ∧
    ∃ b ∈ K, pairSet time b ∈ t ∧ H.represents C host seq value key b

def word (host key seq token arg time : S.{u}) : List S.{u} → S.{u} → Prop
  | [], u => H.one host u
  | i :: is, u => ∃ x ∈ H.pool, H.atSlot C host key seq token arg i time x ∧
      ∃ y ∈ H.pool, word host key seq token arg time is y ∧ H.mul host x y u

def compatibleAt (L : List S.{u}) (host key seq token arg : S.{u}) :=
  H.test O K host key seq ∧ C.label key seq token ∧
    ∀ i ∈ L, ∀ k ∈ O, ∃ x ∈ H.pool, H.atSlot C host key seq token arg i k x

def compatible (L : List S.{u}) (host arg : S.{u}) :=
  ∃ j ∈ K, ∃ s ∈ C.streams, ∃ a ∈ K, H.compatibleAt C L host j s a arg

def read (L : List S.{u}) (host arg k : S.{u}) :=
  ∃ j ∈ K, ∃ s ∈ C.streams, ∃ a ∈ K, H.compatibleAt C L host j s a arg ∧
    ∃ u ∈ H.pool, H.word C host j s a arg k L u ∧ H.accepts O K host j s u

theorem atSlotD (hh : T c R h) (hj : T c R j) (hs : T c R s) (ha : T c R a)
    (ht : T c R t) (hi : T c R i) (hw : T c R w) (hx : T c R x) :
    D c R (fun z => H.atSlot C (h z) (j z) (s z) (a z) (t z) (i z) (w z) (x z)) :=
  (con c C.kappa).some ((ht.wk.edge hi.wk (var c)).and
    ((con c C.streamsIn).some ((C.labelD ha.wk.wk (var c) (var c).wk).and
      ((con c C.kappa).some ((((var c).wk).edge hw.wk.wk.wk (var c)).and
        (H.representsD C hh.wk.wk.wk hs.wk.wk.wk hx.wk.wk.wk hj.wk.wk.wk (var c)))))))

theorem wordD (hL : ∀ i ∈ L, i ∈ V) (hh : T c R h) (hj : T c R j) (hs : T c R s)
    (ha : T c R a) (ht : T c R t) (hw : T c R w) (hx : T c R x) :
    D c R (fun z => H.word C (h z) (j z) (s z) (a z) (t z) (w z) L (x z)) := by
  induction L generalizing A with
  | nil => exact H.oneD hh hx
  | cons i is ih =>
    have tail := fun j hj' => hL j (List.mem_cons_of_mem i hj')
    exact (con c H.poolIn).some
      ((H.atSlotD C hh.wk hj.wk hs.wk ha.wk ht.wk (con c (hL i List.mem_cons_self))
        hw.wk (var c)).and ((con c H.poolIn).some
          ((ih tail hh.wk.wk hj.wk.wk hs.wk.wk ha.wk.wk ht.wk.wk hw.wk.wk (var c)).and
            (H.mulD hh.wk.wk (var c).wk (var c) hx.wk.wk))))

include H in
theorem finiteD {p : S.{u} → A → Prop}
    (hp : ∀ i ∈ L, D c R (p i)) : D c R (fun z => ∀ i ∈ L, p i z) := by
  induction L with
  | nil =>
    exact ((con c H.poolIn).eq (con c H.poolIn)).iff fun _ =>
      iff_of_true (.refl _) (by simp)
  | cons i is ih =>
    exact ((hp i List.mem_cons_self).and (ih fun j hj => hp j
      (List.mem_cons_of_mem i hj))).iff fun _ => by simp

theorem compatibleAtD (hL : ∀ i ∈ L, i ∈ V) (hh : T c R h) (hj : T c R j) (hs : T c R s)
    (ha : T c R a) (ht : T c R t) :
    D c R (fun z => H.compatibleAt C L (h z) (j z) (s z) (a z) (t z)) :=
  (H.testD C hh hj hs).and ((C.labelD hj hs ha).and
    (H.finiteD fun _ hi => (con c C.omega).all ((con c H.poolIn).some
      (H.atSlotD C hh.wk.wk hj.wk.wk hs.wk.wk ha.wk.wk ht.wk.wk (con c (hL _ hi))
        (var c).wk (var c)))))

theorem readD (hL : ∀ i ∈ L, i ∈ V) (hh : T c R h) (ht : T c R t) (hw : T c R w) :
    D c R (fun z => H.read C L (h z) (t z) (w z)) :=
  (con c C.kappa).some ((con c C.streamsIn).some ((con c C.kappa).some
    ((H.compatibleAtD C hL hh.wk.wk.wk (var c).wk.wk (var c).wk (var c) ht.wk.wk.wk).and
      ((con c H.poolIn).some
        ((H.wordD C hL hh.wk.wk.wk.wk (var c).wk.wk.wk (var c).wk.wk (var c).wk
          ht.wk.wk.wk.wk hw.wk.wk.wk.wk (var c)).and
            (H.acceptsD C hh.wk.wk.wk.wk (var c).wk.wk.wk (var c).wk.wk (var c)))))))

theorem zeroBit (bad : ¬ H.compatible C L host arg) : ¬ H.read C L host arg time := by
  rintro ⟨j,hj,s,hs,a,ha,ok,_⟩
  exact bad ⟨_,hj,_,hs,_,ha,ok⟩

end Hosts

end IU1795.Ordinary
end
