import IU892MCategory
import IU892DMeasureOpen
import IU892DPasteCodes

/-! Open sets are coded by the real marking precisely those word
indices whose cylinders they contain. Closed sets use the open
complement. Choice is applied only to reals of the same model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
open Paste
variable {w c b a W y R : M}

def OpenCode (W c y a : M) : Prop := ∀ x, x ∈ₘ a ↔
  x ∈ₘ c ∧ ∃ j s, Get W j s ∧ Marked y j ∧ Sub s x

theorem openCodeD {α : Type*} (W c y a : α) :
    D fun e : α → M => OpenCode (e W) (e c) (e y) (e a) := by
  unfold OpenCode
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom
  apply D.ex; apply D.ex; apply D.conj; apply D.Get; apply D.conj; apply dMarked; apply D.sub

theorem closedD {α : Type*} (a c w : α) :
    D fun e : α → M => Closed (e a) (e c) (e w) := by
  unfold Closed
  apply D.conj; apply D.sub; apply D.ex; apply D.conj; apply D.DiffSet; apply D.OpenIn

theorem OpenCode.unique (Z : ZF M) (ha : OpenCode W c y a) (hb : OpenCode W c y b) :
    a = b := Z.ext fun x => (ha x).trans (hb x).symm

theorem OpenCode.openIn (hW : ListsWords W w) (ha : OpenCode W c y a) : OpenIn a c w := by
  refine ⟨fun x hx => ((ha x).mp hx).1,fun x hx => ?_⟩
  obtain ⟨_,j,s,hs,hm,hsx⟩ := (ha x).mp hx
  exact ⟨s,(hW.2 s).mp ⟨j,hs⟩,hsx,fun t ht hst =>
    (ha t).mpr ⟨ht,j,s,hs,hm,hst⟩⟩

theorem open_code (Z : ZF M) (hc : CantorSpace c w) (hW : ListsWords W w)
    (ha : OpenIn a c w) : ∃ y, y ∈ₘ c ∧ OpenCode W c y a := by
  obtain ⟨y,hy,hm⟩ := marked_real Z hc (fun e => ∃ s, Get (e (param W)) (e arg) s ∧
    ∀ x, x ∈ₘ e (param c) → Sub s x → x ∈ₘ e (param a)) (by
      apply D.ex; apply D.conj; apply D.Get; apply D.all; apply D.imp; apply D.atom
      apply D.imp; apply D.sub; apply D.atom)
  change ∀ j, j ∈ₘ w → (Marked y j ↔ ∃ s, Get W j s ∧ ∀ x, x ∈ₘ c → Sub s x → x ∈ₘ a) at hm
  refine ⟨y,hy,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨s,hs,hsx,h⟩ := ha.2 x hx
    obtain ⟨j,hj⟩ := (hW.2 s).mpr hs
    exact ⟨ha.1 _ hx,j,s,hj,(hm j (hW.1.domain hj)).mpr ⟨s,hj,h⟩,hsx⟩
  · rintro ⟨hxc,j,s,hj,hmark,hsx⟩
    obtain ⟨t,ht,h⟩ := (hm j (hW.1.domain hj)).mp hmark
    have eq := hW.1.2.2 _ _ _ ht hj
    subst t
    exact h x hxc hsx

/-- Choose one open set per internal natural number from the given
internal relation, using the model's choice of a sequence of reals. -/
theorem choose_open (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hW : ListsWords W w) (hR : ∀ i, i ∈ₘ w → ∃ b, OpenIn b c w ∧ Get R i b) :
    ∃ f, Graph f w ∧ ∀ i b, Get f i b → OpenIn b c w ∧ Get R i b := by
  obtain ⟨p,hp⟩ := Z.product w c
  obtain ⟨Q,_,hQ⟩ := Z.relation hp (fun e => ∃ b, Get (e (par R)) (e fstV) b ∧
    OpenCode (e (par W)) (e (par c)) (e sndV) b)
    (by apply D.ex; apply D.conj; apply D.Get; apply openCodeD)
  change ∀ i y, Get Q i y ↔ i ∈ₘ w ∧ y ∈ₘ c ∧ ∃ b, Get R i b ∧ OpenCode W c y b at hQ
  obtain ⟨Y,hY,hsel⟩ := choose_reals Z hw ad hc (A := Q) (by
    intro i hi
    obtain ⟨b,hb,hr⟩ := hR i hi
    obtain ⟨y,hy,hcode⟩ := open_code Z hc hW hb
    exact ⟨y,hy,(hQ i y).mpr ⟨hi,hy,b,hr,hcode⟩⟩)
  obtain ⟨s,hs⟩ := Z.power c
  obtain ⟨f,hf,he⟩ := Z.makeMap w s (fun e => ∃ y, Get (e (par Y)) (e fstV) y ∧
    OpenCode (e (par W)) (e (par c)) y (e sndV))
    (by apply D.ex; apply D.conj; apply D.Get; apply openCodeD) (by
      intro i hi
      obtain ⟨y,hy⟩ := hY.total hi
      obtain ⟨_,_,b,_,hb⟩ := (hQ i y).mp (hsel i y hy)
      refine ⟨b,⟨(hs b).mpr (hb.openIn hW).1,y,hy,hb⟩,?_⟩
      rintro t ⟨_,z,hz,ht⟩
      have eq := hY.single hz hy
      subst z
      exact OpenCode.unique Z ht hb)
  change ∀ i b, Get f i b → ∃ y, Get Y i y ∧ OpenCode W c y b at he
  refine ⟨f,hf.1,fun i b h => ?_⟩
  obtain ⟨y,hy,hb⟩ := he _ _ h
  obtain ⟨_,_,v,hr,hv⟩ := (hQ i y).mp (hsel i y hy)
  exact ⟨hb.openIn hW,hv.unique Z hb ▸ hr⟩

theorem reverse_diff (ha : Sub a c) (hb : DiffSet b c a) : DiffSet a c b := by
  intro x
  rw [hb x]
  exact ⟨fun h => ⟨ha _ h,fun k => k.2 h⟩,
    fun h => Classical.byContradiction fun k => h.2 ⟨h.1,k⟩⟩

theorem choose_closed (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hW : ListsWords W w) (hR : ∀ i, i ∈ₘ w → ∃ b, Closed b c w ∧ Get R i b) :
    ∃ f, Graph f w ∧ ∀ i b, Get f i b → Closed b c w ∧ Get R i b := by
  obtain ⟨s,hs⟩ := Z.power c
  obtain ⟨p,hp⟩ := Z.product w s
  obtain ⟨Q,_,hQ⟩ := Z.relation hp (fun e => ∃ b, Get (e (par R)) (e fstV) b ∧
    DiffSet b (e (par c)) (e sndV)) (by apply D.ex; apply D.conj; apply D.Get; apply D.DiffSet)
  change ∀ i u, Get Q i u ↔ i ∈ₘ w ∧ u ∈ₘ s ∧ ∃ b, Get R i b ∧ DiffSet b c u at hQ
  obtain ⟨g,hg,hsel⟩ := choose_open Z hw ad hc hW (R := Q) (by
    intro i hi
    obtain ⟨b,⟨hb,u,hu,hop⟩,hr⟩ := hR i hi
    exact ⟨u,hop,(hQ i u).mpr ⟨hi,(hs u).mpr hop.1,b,hr,reverse_diff hb hu⟩⟩)
  obtain ⟨f,hf,he⟩ := Z.makeMap w s (fun e => ∃ u, Get (e (par g)) (e fstV) u ∧
    DiffSet (e sndV) (e (par c)) u) (by apply D.ex; apply D.conj; apply D.Get; apply D.DiffSet)
    (by
      intro i hi
      obtain ⟨u,hu⟩ := hg.2.1 _ hi
      obtain ⟨b,hb⟩ := Z.diff c u
      refine ⟨b,⟨(hs b).mpr (fun x h => ((hb x).mp h).1),u,hu,hb⟩,?_⟩
      rintro t ⟨_,v,hv,ht⟩
      have eq := hg.2.2 _ _ _ hv hu
      subst v
      exact Z.ext fun x => (ht x).trans (hb x).symm)
  change ∀ i b, Get f i b → ∃ u, Get g i u ∧ DiffSet b c u at he
  refine ⟨f,hf.1,fun i b h => ?_⟩
  obtain ⟨u,hu,hb⟩ := he _ _ h
  obtain ⟨hop,hq⟩ := hsel _ _ hu
  obtain ⟨_,_,v,hr,hv⟩ := (hQ i u).mp hq
  have eq : v = b := Z.ext fun x => (hv x).trans (hb x).symm
  exact ⟨⟨(hs _).mp (hf.range h),u,reverse_diff hop.1 hb,hop⟩,eq ▸ hr⟩

#check open_code
#check choose_open
#check choose_closed
#print axioms openCodeD
#print axioms closedD
#print axioms OpenCode.unique
#print axioms OpenCode.openIn
#print axioms open_code
#print axioms choose_open
#print axioms reverse_diff
#print axioms choose_closed
end DMeasure
end IU.SmallTests
