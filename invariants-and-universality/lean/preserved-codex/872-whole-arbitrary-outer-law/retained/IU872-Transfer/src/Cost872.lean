import Index872
import Outer872

/-!
Intrinsic null tests on the fair array space. I is any subset of omega.
At stage n the window consists of cells (i,j) with i in I ∩ n, j in n.
Smallness is measured with finite injections only. Neither real numbers
nor externally countable lists of covers occur in this definition.
-/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

def two := M.succ (M.succ M.zero)
def Cells (I n K : V) := ∀ t, M.E t K ↔
  ∃ i j, M.E i I ∧ M.E i n ∧ M.E j n ∧ t = M.op i j
def Bits (K H : V) := ∀ f, M.E f H ↔ M.IsFun f K M.two
def Cross (P B C : V) := ∀ z, M.E z C ↔ ∃ x y, M.E x P ∧ M.E y B ∧ z = M.op x y
def Matches (f z : V) :=
  ∀ i j v, M.App f (M.op i j) v → ∃ t, M.App z i t ∧ M.App t j v

def SquareOpen (I R O : V) :=
  M.Sub O R ∧ ∀ z, M.E z O →
    ∃ n K f, M.E n M.N ∧ M.Cells I n K ∧ M.IsFun f K M.two ∧ M.Matches f z ∧
      ∀ w, M.E w R → M.Matches f w → M.E w O

/-- B consists of the assignments whose whole cylinder is in O. -/
def Inside (H R O B : V) :=
  ∀ f, M.E f B ↔ M.E f H ∧ ∀ z, M.E z R → M.Matches f z → M.E z O

/-- The finite test |2^k| |B| ≤ |H|, for all stages. -/
def Cheap (I R k O : V) :=
  ∀ n, M.E n M.N → ∃ K H B P C g,
    M.Cells I n K ∧ M.Bits K H ∧ M.Inside H R O B ∧ M.Bits k P ∧
      M.Cross P B C ∧ M.Injects g C H

def CostCover (I R k O : V) := M.SquareOpen I R O ∧ M.Cheap I R k O

/-- Probability one of the pullback of A by g. -/
def Full (I R g A : V) :=
  ∀ k, M.E k M.N → ∃ O, M.CostCover I R k O ∧
    ∀ z, M.E z R → (∃ d, M.App g z d ∧ M.E d A) ∨ M.E z O

def LawCode (I R g Y W : V) := ∀ A, M.E A W ↔ M.Sub A Y ∧ M.Full I R g A

set_option maxHeartbeats 3000000 in
theorem cost_fo (I R : V) : M.FO (fun z : V × V => M.CostCover I R z.1 z.2) := by
  unfold CostCover SquareOpen Cheap Inside Matches Bits Cells Cross Injects Sub IsFun
  zf_form

theorem full_fo (I R g : V) : M.FO (M.Full I R g) := by
  unfold Full
  apply FO.all
  apply FO.imp
  · zf_form
  apply FO.ex
  apply FO.and
  · exact FO.subst₂ (p := M.CostCover I R) (M.cost_fo I R) (.prev .last) .last
  · zf_form

namespace Model
variable {M} (h : M.Model) {I R g Y W k O : V}
include h
theorem cells_exist (I n : V) : ∃ K, M.Cells I n K := by
  obtain ⟨K,e⟩ := h.sep (h.prod I n)
    (fun t => ∃ i j, M.E i I ∧ M.E i n ∧ M.E j n ∧ t = M.op i j) (by zf_form)
  refine ⟨K,fun t => (e t).trans ⟨And.right,fun a => ⟨?_,a⟩⟩⟩
  obtain ⟨i,j,hi,_,hj,rfl⟩ := a
  exact h.op_mem.mpr ⟨hi,hj⟩

theorem inside_exists (H R O : V) : ∃ B, M.Inside H R O B :=
  h.sep H (fun f => ∀ z, M.E z R → M.Matches f z → M.E z O) (by unfold Matches; zf_form)

/-- Eliminate the auxiliary witnesses in the price condition. -/
theorem cheap_iff : M.Cheap I R k O ↔ ∀ n, M.E n M.N → ∀ K, M.Cells I n K →
    ∀ B, M.Inside (h.space K M.two) R O B →
      ∃ g, M.Injects g (h.prod (h.space k M.two) B) (h.space K M.two) := by
  constructor
  · intro hc n hn K hk B hb
    obtain ⟨L,H,A,P,C,g,hl,hh,ha,hp,he,hg⟩ := hc n hn
    have l : L = K := h.ext fun z => (hl z).trans (hk z).symm
    subst L
    have e : H = h.space K M.two := h.ext fun z => (hh z).trans h.space_iff.symm
    subst H
    have a : A = B := h.ext fun z => (ha z).trans (hb z).symm
    subst A
    have p : P = h.space k M.two := h.ext fun z => (hp z).trans h.space_iff.symm
    subst P
    have c : C = h.prod (h.space k M.two) B := h.ext fun z => (he z).trans h.prod_iff.symm
    exact ⟨g,c ▸ hg⟩
  · intro hc n hn
    obtain ⟨K,hk⟩ := h.cells_exist I n
    obtain ⟨B,hb⟩ := h.inside_exists (h.space K M.two) R O
    obtain ⟨g,hg⟩ := hc n hn K hk B hb
    exact ⟨K,_,B,_,_,g,hk,fun _ => h.space_iff,hb,fun _ => h.space_iff,fun _ => h.prod_iff,hg⟩

theorem law_exists (I R g Y : V) : ∃ W, M.LawCode I R g Y W ∧
    ∀ T, M.LawCode I R g Y T → T = W := by
  obtain ⟨W,e⟩ := h.sep (M.pow Y) _ (M.full_fo I R g)
  have u : M.LawCode I R g Y W := fun A => (e A).trans (and_congr h.pow Iff.rfl)
  exact ⟨W,u,fun _ t => h.ext fun z => (t z).trans (u z).symm⟩

theorem law_mass (l : M.LawCode I R g Y W) {p : M.El Y → Prop} {A : V}
    (a : M.Rep Y p A) : M.Mass Y W p ↔ M.Full I R g A :=
  (h.mass_rep a).trans ((l A).trans (and_iff_right a.1))

theorem law_typed (l : M.LawCode I R g Y W) : M.Sub W (M.pow Y) :=
  fun A e => h.pow.mpr (((l A).mp e).1)

end Model
end IU872.ZF.Ops
