import IU841Ordinal
import IU841Codes
import IU822Degree

/-!
§8.4.6. Raw tapes and their images in the degree quotient. All subsets
and graph parameters are in the original membership structure.
-/
open FirstOrder FirstOrder.Language IU841 IU841.Link
namespace IU846
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K L T V x : M}

def DegreeMap (d : Data M) : Prop :=
  ∀ t y, ap d.q t y → IU822Internal.degreeOf y t

def twoValued (d : Data M) (P : M) : Prop :=
  ∀ A y, ap P A y → y = d.O ∨ y = d.I

def MartinLaw (d : Data M) (P : M) : Prop :=
  d.prob d.Y P ∧ twoValued d P ∧ ∀ A, sub A d.Y → (ap P A d.I ↔
    ∃ r, E r d.C ∧ ∀ y, E y d.Y → IU822Internal.above y r → E y A)

def BaireLaw (d : Data M) (P : M) : Prop :=
  d.prob d.Y P ∧ twoValued d P ∧ ∀ A, sub A d.Y → (ap P A d.I ↔
    ∃ B, spec B (fun t => ∃ y, ap d.q t y ∧ E y A) ∧ IU822Internal.comeager B)

def oracleRow (d : Data M) (T x : M) : Prop :=
  ∀ t, IU822Internal.turingLe x t →
    ∀ n a, ap T n a → n ≠ d.z → Data.rect a x t

def categoryRow (d : Data M) (V x : M) : Prop :=
  ∃ B, IU822Internal.comeager B ∧
    ∀ t, E t B → ∀ n a, ap V n a → n ≠ d.z → Data.rect a x t

def dualRow (d : Data M) (P Q U x : M) : Prop :=
  ∃ A, sub A d.Y ∧ spec A (d.hit U x) ∧ ap P A d.I ∧ ap Q A d.I

theorem pullSet (h : d.Inputs K) (A : M) :
    ∃ B, spec B (fun t => ∃ y, ap d.q t y ∧ E y A) := by
  have hd : (Set.univ : Set M).Definable₁ Language.graph {t | ∃ y, ap d.q t y ∧ E y A} := by
    change Form.P (fun v : Fin 1 → M => ∃ y, ap d.q (v 0) y ∧ E y A)
    apply Form.ex
    exact Form.both (Form.apDef (Form.param _) (Form.varAt _) (Form.varAt _))
      (Form.mem (Form.varAt _) (Form.param _))
  obtain ⟨B,hB⟩ := h.zf.separation _ hd d.C
  refine ⟨B,fun t => (hB t).trans ⟨And.right,fun p => ⟨?_,p⟩⟩⟩
  obtain ⟨_,ty,_⟩ := p
  exact (apTyped h.quotientMap.1 ty).1

theorem readRows (h : d.Inputs K) {P Q U : M} (q : DegreeMap d)
    (mp : MartinLaw d P) (bq : BaireLaw d Q)
    (tu : d.covers U T) (vu : d.covers U V)
    (xc : E x d.C) (rt : oracleRow d T x) (rv : categoryRow d V x) :
    dualRow d P Q U x := by
  obtain ⟨A,ay,eq⟩ := h.sectionSet U x
  refine ⟨A,ay,eq,(mp.2.2 A ay).mpr ⟨x,xc,?_⟩,(bq.2.2 A ay).mpr ?_⟩
  · rintro y yy ⟨t,ty,xt⟩
    obtain ⟨w,qw⟩ := (h.fibers y yy).1
    have tc := (binary822 h t).mp xt.2.1
    obtain ⟨z,⟨_,qz⟩,_⟩ := h.quotientMap.2 _ tc
    have yz := IU822Internal.degreeOf.unique (zf822 h.zf)
      ((q w y qw).changeRepresentative ty) (q t z qz)
    subst z
    exact (eq _).mpr (tu x xc y ⟨t,qz,rt t xt⟩)
  · obtain ⟨B,hB⟩ := pullSet h A
    obtain ⟨D,⟨dc,f,g,seq,nd,cover⟩,inside⟩ := rv
    refine ⟨B,hB,?_,f,g,seq,nd,?_⟩
    · intro t tb
      obtain ⟨y,ty,_⟩ := (hB t).mp ((memDef _ _).mp tb)
      exact (binary822 h t).mpr (apTyped h.quotientMap.1 ty).1
    · intro t bt nt
      apply cover t bt
      intro td
      obtain ⟨y,⟨_,ty⟩,_⟩ := h.quotientMap.2 t ((binary822 h t).mp (dc t td))
      exact nt ((memDef _ _).mpr ((hB t).mpr
        ⟨y,ty,(eq y).mpr (vu x xc y ⟨t,ty,inside t ((memDef _ _).mp td)⟩)⟩))

end IU846
