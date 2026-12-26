import IU1636NodeLabels

/-! The names of the generators and annihilator points preserve and
reflect equality. None of the repairs changes the guest rectangle. -/
noncomputable section
namespace IU.Model1636.Hosts.Semi.Nodes
open Steps IU1632 IU1645 IU.Root.Ch17.JointGroups.Boundary SemigroupTests
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {E : Theory A} {D : Table A}
variable {p q : A} {G : Semi A} {x y o : Point A} {U : Ultra A}

theorem sq_ext (G : Semi A) (p : A) (he : q ≤ x.agree y) : q ⊓ G.square p x ≤ G.square p y := by
  unfold square
  simp only [inf_iSup_eq]
  refine iSup_mono fun i => iSup_mono fun j =>
    le_inf (inf_le_right.trans inf_le_left)
      (Test.trans (inf_le_right.trans inf_le_right) (inf_le_left.trans he))

theorem same_pieces (hx : visible x U) (hy : visible y U) :
    chosen x U = chosen y U ↔ U.holds (x.agree y) := by
  refine ⟨fun h => ?_,atom_agree hx hy⟩
  unfold visible at hx
  rw [h] at hx
  exact U.up (le_iSup (fun i => x.piece i ⊓ y.piece i) _) (U.meet hx hy)

namespace LabelsFor
variable (a : LabelsFor D G p o)

theorem node_eq (hq : q ≤ p) (he : q ≤ x.agree y) (hu : U.holds q)
    (hx : a.good x U) (hy : a.good y U) :
    a.node E x U = a.node E y U := by
  have hs : U.holds (G.square p x) ↔ U.holds (G.square p y) :=
    ⟨fun h => U.up (sq_ext G p he) (U.meet hu h),
     fun h => U.up (sq_ext G p (rev he)) (U.meet hu h)⟩
  have hl := U.up (a.loc _ hq _ _ he) hu
  simp only [node,tagAt,hs,atom_agree hx.1 hy.1 (U.up he hu),
    atom_agree hx.2.1 hy.2.1 (U.up inf_le_left hl),
    atom_agree hx.2.2 hy.2.2 (U.up inf_le_right hl)]

theorem node_ne (ht : Triple E) (hg : G.Models p E o) (hq : q ≤ p)
    (hx : G.has q x) (hy : G.has q y) (he : q ≤ (x.agree y)ᶜ) (hu : U.holds q)
    (gx : a.good x U) (gy : a.good y U) :
    ¬TrivialLaw.{0} (shortTheory E U) ∧ a.node E x U ≠ a.node E y U := by
  have hn := (U.neg _).mp (U.up he hu)
  constructor
  · intro h
    have ex := (repairs ht (hg.restrict hq) hx hy hu).trivial h
    have ey := (repairs ht (hg.restrict hq) hy hx hu).trivial h
    exact hn (U.up (Test.trans inf_le_left (rev inf_le_right)) (U.meet ex ey))
  · intro h
    apply hn
    apply (same_pieces gx.1 gy.1).mp
    apply a.σ.injective
    unfold node at h
    split at h <;> split at h
    · exact Node.ann.inj h
    · contradiction
    · contradiction
    · exact congrArg Prod.fst (Node.gen.inj h)

theorem product (ht : Triple E) (hg : G.Models p E o) (hq : q ≤ p)
    (hx : G.has q x) (hy : G.has q y) (hu : U.holds q)
    (gx : a.good x U) (gy : a.good y U)
    (gs : visible (G.mul x y) U) (gt : visible (G.mul y x) U) :
    a.node E (G.mul x y) U = a.node E x U * a.node E y U := by
  have hU := U.up hq hu
  obtain ⟨h₀,hz⟩ := a.origin U hU
  have constant (he : U.holds ((G.mul x y).agree o)) : a.σ (chosen (G.mul x y) U) = z :=
    (congrArg a.σ (atom_agree gs h₀ he)).trans hz
  have hxy := U.up (in_square hq hx hy) hu
  unfold node
  rw [ite_eq_left hxy]
  by_cases h₁ : U.holds (G.square p x)
  · have e := constant (U.up ((square_ann ht hg hy).trans inf_le_left) (U.meet hu h₁))
    rw [ite_eq_left h₁,e]
    split <;> rfl
  rw [ite_eq_right h₁]
  by_cases h₂ : U.holds (G.square p y)
  · have e := constant (U.up ((square_ann ht hg hx).trans inf_le_right) (U.meet hu h₂))
    rw [ite_eq_left h₂,e]
    rfl
  rw [ite_eq_right h₂]
  have h₃ : D U (a.tagAt x U).2.1 (a.tagAt y U).2.2 = a.σ (chosen (G.mul x y) U) :=
    a.raw q hq x y hx hy U hu gx.2.1 gy.2.2 gs
  have h₄ : D U (a.tagAt y U).2.1 (a.tagAt x U).2.2 = a.σ (chosen (G.mul y x) U) :=
    a.raw q hq y x hy hx U hu gy.2.1 gx.2.2 gt
  change Node.ann (a.σ (chosen (G.mul x y) U)) =
    (Node.ann (SemigroupTests.read (shortTheory E U) z (D U) (a.tagAt x U) (a.tagAt y U)) :
      Node (shortTheory E U) z (D U))
  apply congrArg Node.ann
  have test := repairs ht (hg.restrict hq) hx hy hu
  unfold SemigroupTests.read
  split
  · next hn =>
      rcases hn with hn|⟨h,hs⟩|⟨hc,hn⟩
      · exact constant (test.null hn)
      · have e : a.σ (chosen x U) = a.σ (chosen y U) := congrArg Prod.fst h
        exact constant (test.square hs ((same_pieces gx.1 gy.1).mp (a.σ.injective e)))
      · exact (hn (h₃.trans ((congrArg a.σ (atom_agree gs gt (test.comm hc))).trans h₄.symm))).elim
  · exact h₃.symm

theorem receive (a : LabelsFor D G p o) (B : Host E D) (ht : Triple E) (hg : G.Models p E o) :
    ∃ f, G.Embeds B.C.object p f ∧ p ≤ (f o).agree (B.C.encode 0) := by
  choose f hf using a.locate B
  refine ⟨f,⟨fun _ hq _ _ => hq.trans (hf _).1,?_,?_⟩,?_⟩
  · intro q hq x y hx hy
    constructor
    · intro he
      apply dense
      intro r hr hrq
      obtain ⟨c,hc,hcr,hx'⟩ := a.find x hr
      obtain ⟨b,hb,hbc,hy'⟩ := a.find y hc
      have hbr := hbc.trans hcr
      have hbp := hbr.trans (hrq.trans hq)
      exact ⟨b,hb,hbr,((hf x).mono hbp).equal ((hf y).mono hbp) (fun U hu _ =>
        a.node_eq hq he (U.up (hbr.trans hrq) hu) (hx' _ (U.up hbc hu)) (hy' _ hu))⟩
    · intro hf'
      apply dense
      intro r hr hrq
      by_cases h : ⊥ < r ⊓ x.agree y
      · exact ⟨_,h,inf_le_left,inf_le_right⟩
      have he : r ≤ (x.agree y)ᶜ := le_compl_iff_disjoint_right.mpr
        (disjoint_iff_inf_le.mpr (by by_contra hn; exact h (lt_iff_le_not_ge.mpr ⟨bot_le,hn⟩)))
      obtain ⟨c,hc,hcr,hx'⟩ := a.find x hr
      obtain ⟨b,hb,hbc,hy'⟩ := a.find y hc
      have hbr := hbc.trans hcr
      have hbp := hbr.trans (hrq.trans hq)
      have hne := ((hf x).mono hbp).different ((hf y).mono hbp) (fun U hu =>
        a.node_ne ht hg (hrq.trans hq) (hrq.trans hx) (hrq.trans hy) he
          (U.up hbr hu) (hx' _ (U.up hbc hu)) (hy' _ hu))
      exact (hb.not_ge ((le_inf ((hbr.trans hrq).trans hf') hne).trans_eq inf_compl_eq_bot)).elim
  · intro q hq x y hx hy
    apply dense
    intro r hr hrq
    obtain ⟨c,hc,hcr,hx'⟩ := a.find x hr
    obtain ⟨b,hb,hbc,hy'⟩ := a.find y hc
    obtain ⟨d,hd,hdb,hd'⟩ := visit (G.mul x y) hb
    obtain ⟨l,hl,hld,hl'⟩ := visit (G.mul y x) hd
    have hlb := hld.trans hdb
    have hlc := hlb.trans hbc
    have hlr := hlc.trans hcr
    have hlp := hlr.trans (hrq.trans hq)
    exact ⟨l,hl,hlr,((hf _).mono hlp).equal
      (((hf x).mono hlp).product ((hf y).mono hlp)) (fun U hu _ =>
        a.product ht hg hq hx hy (U.up (hlr.trans hrq) hu) (hx' U (U.up hlc hu))
          (hy' U (U.up hlb hu)) (hd' U (U.up hld hu)) (hl' U hu))⟩
  · refine (hf o).equal (Host.Represents.zero B p) fun U hu _ => ?_
    have hs : p ≤ G.square p o := le_iSup_of_le o (le_iSup_of_le o
      (le_inf (le_inf (le_inf le_rfl hg.zero) hg.zero) (hg.left _ le_rfl o hg.zero)))
    rw [node,ite_eq_left (U.up hs hu),(a.origin U hu).2]
    rfl

end LabelsFor
end IU.Model1636.Hosts.Semi.Nodes
