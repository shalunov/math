import RR.ModelPlan
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery

abbrev Bi (M : Model.{u}) := Real M → Real M → Real M

def BiD (B : Bi M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M},
    RV A x → RV A y → RV A (fun t => B (x t) (y t))

def fromCode (M : Model.{u}) (C : M.obj) (x y : Real M) :=
  view M (read M C (join x y).v)

theorem codeD {C : Γ → M.obj} {X Y : Γ → Real M}
    (d : V A C) (x : RV A X) (y : RV A Y) :
    RV A (fun z => fromCode M (C z) (X z) (Y z)) :=
  RV.view (d.rd (x.join y).v)

theorem coded (M : Model.{u}) (C : M.obj) : BiD (fromCode M C) :=
  fun x y => codeD (V.const _) x y

theorem join_inj {r s : Real M} (h : join x y = join r s) : x = r ∧ y = s := by
  constructor
  · apply Real.by_bit
    intro i
    rw [←(join_spec x y i).1,h,(join_spec r s i).1]
  apply Real.by_bit
  intro i
  rw [←(join_spec x y i).2,h,(join_spec r s i).2]

theorem encode_bi {B : Bi M} (d : BiD B) : ∃ C, fromCode M C = B := by
  let P := fun z => ∃ x y : Real M, z = M.ordered (join x y).v (B x y).v
  have p : D (base M) P := by
    apply D.exR
    apply D.exR
    let x := (RV.view (V.last (base M))).up
    let y := RV.view (V.last (base M).up)
    exact (V.root M).up.up.eq ((x.join y).v.ord (d x y).v)
  obtain ⟨C,h⟩ := sep (M.power (M.power (M.power M.omega))) p
  refine ⟨C,?_⟩
  funext x y
  have e : read M C (join x y).v = (B x y).v := by
    apply pick_spec (p:=M.atPair C (join x y).v)
    · exact (h _).mpr ⟨pair_bound ((M.power_spec _ _).mpr (join x y).sub)
        ((M.power_spec _ _).mpr (B x y).sub),x,y,rfl⟩
    intro z k
    obtain ⟨r,s,v⟩ := ((h _).mp k).2
    obtain ⟨l,q⟩ := op_inj (M:=M) v
    obtain ⟨rfl,rfl⟩ := join_inj (Real.ext l)
    exact q
  rw [fromCode,e,view_eq]

def Sub (B C : Bi M) := ∀ x y k, bit (B x y) k = 1 → bit (C x y) k = 1

theorem sub_anti {B C : Bi M} (v : Sub B C) (w : Sub C B) : B = C := by
  funext x y
  apply Real.by_mem
  intro k
  rw [←bit_one,←bit_one]
  exact ⟨v x y k,w x y k⟩

end Lottery

end Listing
end RR.Internal
