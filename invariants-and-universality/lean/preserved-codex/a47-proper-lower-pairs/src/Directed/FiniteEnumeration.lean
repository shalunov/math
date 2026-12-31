import Directed.LabelHandOff
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Labels
open RR.Internal.Consumer MaskRead
variable {D₀ : Real M → Prop} {Φ : Real M → Real M}
set_option maxHeartbeats 1900000
set_option maxRecDepth 4500

variable {I : M.obj}

/-- An internal bijection from the initial segment of length k to I.
Only its graph on that segment is inspected. -/
def finiteSet (M : Model.{u}) (I : M.obj) :=
  ∃ (k : N M) (G : M.obj),
    (∀ i : N M, i < k → ∃ d, ∀ z, M.atPair G i.v z ↔ z = d) ∧
    (∀ i : N M, i < k → ∀ j : N M, j < k →
      ∀ d, M.atPair G i.v d → M.atPair G j.v d → i = j) ∧
    ∀ d, M.mem d I ↔ ∃ i : N M, i < k ∧ M.atPair G i.v d

def finiteDegrees (M : Model.{u}) (I : M.obj) :=
  finiteSet M I ∧ ∀ d, M.mem d I → ∃ y : Real M, d = degree y

theorem Presents.finite (h : Presents I k W) : finiteDegrees M I := by
  let i := Num.norm (V.root M)
  obtain ⟨G,p⟩ := replace M.omega ((V.root M).ord (V.degree (columnD (RV.const W) i)))
  have r (j : N M) (d) : M.atPair G j.v d ↔ d = degree (column W j) := by
    rw [Sets.atPair,p]
    constructor
    · rintro ⟨z,_,e⟩
      obtain ⟨l,u⟩ := op_inj (M:=M) e
      rw [←l,asN_v] at u
      exact u
    rintro rfl
    exact ⟨j.v,j.ok,by rw [asN_v]⟩
  refine ⟨⟨k,G,fun j _ => ⟨_,r j⟩,?_,?_⟩,?_⟩
  · intro j a l b d v w
    exact h.1 j a l b (((r j d).mp v).symm.trans ((r l d).mp w))
  · intro d
    exact (h.2 d).trans ⟨fun ⟨j,a,v⟩ => ⟨j,a,(r j d).mpr v.symm⟩,
      fun ⟨j,a,v⟩ => ⟨j,a,((r j d).mp v).symm⟩⟩
  intro d t
  obtain ⟨j,_,v⟩ := (h.2 d).mp t
  exact ⟨_,v.symm⟩

def array (M : Model.{u}) (G : M.obj) := tape (fun i => bit (entry M G (lo i)) (hi i))

theorem array_column (G : M.obj) (i : N M) : column (array M G) i = entry M G i := by
  have q : Inside (fun i => bit (entry M G (lo i)) (hi i)) := by
    let t := Num.norm (V.root M)
    exact graph_exists (bitD (entryD (V.const G) t.lo) t.hi)
  apply Real.by_bit
  intro j
  rw [column_bit,array,q.bit_tape,lo_cp,hi_cp,bit_bool]

theorem finiteDegrees.presentation (ad : AD M) (h : finiteDegrees M I) :
    ∃ k W, Presents I k W := by
  obtain ⟨⟨k,G,t,d,r⟩,v⟩ := h
  let P := fun (i : N M) (x : Real M) => i < k → IU823FO.read M G i.v = degree x
  have a : ChoiceDef M P :=
    fun i x => (i.lt (Num.const k)).imp (((V.const G).rd i.v).eq (V.degree x))
  have u (i) : ∃ x, P i x := by
    by_cases l : i < k
    · obtain ⟨y,z⟩ := t i l
      obtain ⟨x,w⟩ := v y ((r _).mpr ⟨i,l,(z y).mpr rfl⟩)
      exact ⟨x,fun _ => (pick_spec ((z _).mpr rfl) (fun w => (z w).mp)).trans w⟩
    exact ⟨blank M,fun p => (l p).elim⟩
  obtain ⟨Z,b⟩ := real_choice ad a u
  have e (i) (l : i < k) (y) : M.atPair G i.v y ↔ y = degree (column (array M Z) i) := by
    obtain ⟨x,z⟩ := t i l
    rw [array_column,←b i l,show IU823FO.read M G i.v = x from
      pick_spec ((z _).mpr rfl) (fun w => (z w).mp)]
    exact z _
  refine ⟨k,array M Z,?_,fun y => (r y).trans ?_⟩
  · intro i l j m q
    exact d i l j m _ ((e _ l _).mpr rfl) ((e _ m _).mpr q)
  exact ⟨fun ⟨i,l,g⟩ => ⟨i,l,((e i l y).mp g).symm⟩,
    fun ⟨i,l,g⟩ => ⟨i,l,(e i l y).mpr g.symm⟩⟩

end Labels

end Directed
