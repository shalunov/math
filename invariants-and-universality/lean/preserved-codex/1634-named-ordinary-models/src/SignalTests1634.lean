import PanelTests1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

def SignalChoice (M p w : ZFSet.{u}) (t : Bool) :=
  ∃ q ∈ M, ∃ d ∈ M, ∃ e ∈ M, ∃ r ∈ M, PartsG M p q d e r ∧
    ∃ i ∈ M, ∃ z ∈ M, w = pair i z ∧
      (if t then ∃ x ∈ M, HasImage M r i x z else ∃ u ∈ M, u = pair one z ∧ pair i u ∈ r)

include B in
theorem panel_signal_iff (T : GPanel C) {t : Bool} :
    SignalChoice M T.code (pair i z) t ↔
      (if t then ∃ x, Paint T.r i x z else BlockedAt T.r i z) := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,k,_,_,_,_,e,h⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data_inj (show GData T.base T.d T.e T.r = _ from partsG_eq k)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    cases t
    · obtain ⟨_,_,rfl,m⟩ := h
      exact m
    obtain ⟨_,_,_,_,⟨_,_,rfl,rfl⟩,m⟩ := h
    exact ⟨_,m⟩
  intro h
  refine ⟨_,T.view.base_mem,_,T.view.dom,_,T.view.edges,_,T.view.entries.1,T.view.pieces B,?_⟩
  cases t
  · have a := B.unpair (B.transitive T.view.entries.1 (show BlockedAt T.r i z from h))
    exact ⟨_,a.1,_,(B.unpair a.2).2,rfl,_,a.2,rfl,h⟩
  obtain ⟨x,h⟩ := h
  have a := B.unpair (B.transitive T.view.entries.1 h)
  have f := (B.unpair a.2).2
  have m := B.unpair f
  exact ⟨_,a.1,_,m.2,rfl,_,m.1,_,a.2,⟨_,f,rfl,rfl⟩,h⟩

include B v s in
set_option maxHeartbeats 4200000 in
theorem signal_duo (dm : D ∈ M) (h : PanelFamily C D) :
    let test := fun t => relation D (prod c b) (fun p z => SignalChoice M p z t)
    Duo M D (prod c b) (test false) (test true) := by
  let test := fun t => relation D (prod c b) (fun p z => SignalChoice M p z t)
  have w := Ranked.mul B (v.bc B).2 (v.bc B).1
  have k (t) : BoundedRows M omega D (prod c b) (test t) := by
    intro p i
    obtain ⟨T,rfl⟩ := h _ i
    have r := T.view.entries
    have sz : AtMost M omega T.r := ⟨r.1,(v.steps B).1.reduce B r.1 r.2.2⟩
    obtain ⟨E,m,u,l⟩ := sz.domains B B.omega_square v.third.1 r.2.1
    have j := m.times B (T.size B v) B.omega_square
    refine ⟨_,j.1,?_,j.2,?_⟩
    · intro z n
      obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp n
      exact pair_mem_prod.mpr ⟨u a,T.view.graph.1 b⟩
    intro z n a
    obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp n
    have g := (panel_signal_iff B T (t := t)).mp (rel_mem.mp a).2.2
    cases t
    · exact pair_mem_prod.mpr ⟨l _ _ g,T.view.banned B s g⟩
    obtain ⟨_,g⟩ := g
    exact pair_mem_prod.mpr ⟨l _ _ g,(T.image B s g).2.1⟩
  have z := B.transitive B.bits zero_digit
  have o := B.transitive B.bits one_digit
  refine ⟨w,?_,?_,k false,k true,?_⟩
  · exact B.rel dm w.1 (by simp only [SignalChoice,PartsG,Bool.false_eq_true,ite_false]; internal_def)
  · exact B.rel dm w.1 (by simp only [SignalChoice,PartsG,HasImage,Img,ite_true]; internal_def)
  intro p i z j l n
  obtain ⟨T,rfl⟩ := h _ i
  obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp j
  obtain ⟨_,m⟩ := (panel_signal_iff B T (t := true)).mp (rel_mem.mp n).2.2
  exact T.clear B v s m ((panel_signal_iff B T (t := false)).mp (rel_mem.mp l).2.2)
end IU1634.Internal
