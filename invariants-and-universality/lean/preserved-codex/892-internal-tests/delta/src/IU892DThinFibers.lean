import IU892DBaireCatUnion

/-! One internal meager set covers the fibers of every entry of the
model-finite list. Outside the domain of the list each row is empty. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests.Growth
universe u
variable {M : Type u} [L.Structure M] {w c t x m f : M}

theorem avoid_fibers (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (ht : Thin t x c w) (hm : m ∈ₘ w) (hf : MapTo f m c) :
    ∃ b, MeagerIn b c w ∧ ∀ i r y, Get f i r → y ∈ₘ c → HasBoth t x y r → y ∈ₘ b := by
  obtain ⟨p,hp⟩ := Z.power c
  obtain ⟨F,hF,he⟩ := Z.makeMap w p (fun e =>
      ∀ y, y ∈ₘ e sndV ↔ y ∈ₘ e (par c) ∧ ∃ r, Get (e (par f)) (e fstV) r ∧
        HasBoth (e (par t)) (e (par x)) y r)
    (by apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom
        apply D.ex; apply D.conj; apply D.Get; apply D.HasBoth) (by
      intro i _
      obtain ⟨a,ha⟩ := Z.cut c (fun e => ∃ r, Get (e (param f)) (e (param i)) r ∧
        HasBoth (e (param t)) (e (param x)) (e arg) r)
        (by apply D.ex; apply D.conj; apply D.Get; apply D.HasBoth)
      refine ⟨a,⟨(hp a).mpr (fun y hy => ((ha y).mp hy).1),ha⟩,?_⟩
      exact fun a' h => Z.ext fun y => (h.2 y).trans (ha y).symm)
  change ∀ i a, Get F i a → ∀ y, y ∈ₘ a ↔ y ∈ₘ c ∧ ∃ r, Get f i r ∧ HasBoth t x y r at he
  have small (i a : M) (ha : Get F i a) : MeagerIn a c w := by
    by_cases hi : i ∈ₘ m
    · obtain ⟨r,hr⟩ := hf.total hi
      obtain ⟨b,hb,hm⟩ := ht r (hf.range hr)
      apply hm.down
      intro y hy
      obtain ⟨hyc,r',hr',h⟩ := (he i a ha y).mp hy
      exact (hb y).mpr ⟨hyc,hf.single hr' hr ▸ h⟩
    · obtain ⟨_,_,hv⟩ := Paste.vacant Z c w
      apply hv.down
      intro y hy
      obtain ⟨_,_,hr,_⟩ := (he i a ha y).mp hy
      exact (hi (hf.1.domain hr)).elim
  obtain ⟨b,hb,hsub⟩ := meager_bound_seq Z hw ad hc hF.1 small
  refine ⟨b,hb,fun i r y hr hy h => ?_⟩
  obtain ⟨a,ha⟩ := hF.total (hw.closed Z hm _ (hf.1.domain hr))
  exact hsub i a ha y ((he i a ha y).mpr ⟨hy,r,hr,h⟩)

#check avoid_fibers
#print axioms avoid_fibers
end IU.SmallTests.Growth
