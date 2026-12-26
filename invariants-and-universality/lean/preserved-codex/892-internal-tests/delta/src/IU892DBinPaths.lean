import IU892DUsable

/-! On a comeager set in the cylinder, every prefix of the value of t
is a node of the tree of usable bins. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace Growth
open Paste
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F W U H T : M}


theorem rawBin (Z : ZF M) (t x U s : M) : ∃ a, InBin a t x U s :=
  Z.cut U (fun e => ∃ r, HasBoth (e (param t)) (e (param x)) (e arg) r ∧ Sub (e (param s)) r)
    (by apply D.ex; apply D.conj; apply D.HasBoth; apply D.sub)

theorem avoid_bad_bins (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w) (t x U : M) :
    ∃ b, MeagerIn b c w ∧ ∀ y r, y ∈ₘ U → ¬ y ∈ₘ b → HasBoth t x y r → UsablePath t x U c w r := by
  obtain ⟨W,_,_,hW,ew,_⟩ := Pairing.enumerations Z hw
  obtain ⟨v,hv⟩ := Z.power c
  obtain ⟨F,hF,he⟩ := Z.makeMap w v (fun e => ∀ y, y ∈ₘ e sndV ↔ y ∈ₘ e (par c) ∧
    BadBin (e (par W)) (e (par t)) (e (par x)) (e (par U)) (e (par c)) (e (par w)) (e fstV) y)
    (by apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom; apply D.BadBin)
    (by
      intro n _
      obtain ⟨b,hb⟩ := Z.cut c (fun e => BadBin (e (param W)) (e (param t))
        (e (param x)) (e (param U)) (e (param c)) (e (param w)) (e (param n)) (e arg))
        (by apply D.BadBin)
      exact ⟨b,⟨(hv b).mpr (fun y h => ((hb y).mp h).1),hb⟩,
        fun _ h => Z.ext fun y => (h.2 y).trans (hb y).symm⟩)
  change ∀ i b, Get F i b → ∀ y, y ∈ₘ b ↔ y ∈ₘ c ∧ BadBin W t x U c w i y at he
  have hm (i b : M) (hb : Get F i b) : MeagerIn b c w := by
    by_cases h : ∃ y, y ∈ₘ b
    · obtain ⟨y,hy⟩ := h
      obtain ⟨_,s,a,hs,ha,hm,_⟩ := (he i b hb y).mp hy
      apply hm.down
      intro y' hy'
      obtain ⟨_,s',a',hs',ha',_,hy'⟩ := (he i b hb y').mp hy'
      have e := hW.2.2 _ _ _ hs' hs
      subst s'
      exact (ha y').mpr ((ha' y').mp hy')
    · obtain ⟨_,_,he'⟩ := vacant Z c w
      exact he'.down fun y hy => (h ⟨y,hy⟩).elim
  obtain ⟨b,hb,hcov⟩ := meager_bound_seq Z hw ad hc hF.1 hm
  refine ⟨b,hb,?_⟩
  intro y r hy hny hr s hs hsr
  obtain ⟨a,ha⟩ := rawBin Z t x U s
  obtain ⟨i,hi⟩ := (ew s).mpr hs
  obtain ⟨k,hk⟩ := hF.total (hW.domain hi)
  have hya := (ha y).mpr ⟨hy,r,hr,hsr⟩
  exact ⟨a,ha,fun h => hny (hcov i k hk y
    ((he i k hk y).mpr ⟨h.1 y hya,s,a,hi,ha,h,hya⟩))⟩

#check avoid_bad_bins
#print axioms avoid_bad_bins
end Growth
end IU.SmallTests
