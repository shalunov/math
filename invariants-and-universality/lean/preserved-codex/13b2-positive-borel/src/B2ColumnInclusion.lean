import B2ColumnMarker
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open GuardedCode
variable {G : SharpEMDecoder V} {i j n m e r z E : V.obj}
variable {p q : V.obj → V.obj → V.obj → Prop}

def columnArgument (V : ZFCModel.{0}) (_A _U a : V.obj) :=
  V.mem (V.app a V.empty) (V.app a (V.succ V.empty))

def columnSubset (V : ZFCModel.{0}) :=
  columnForall V (fun A U a => columnMarked V A U a → columnArgument V A U a)

def columnSuperset (V : ZFCModel.{0}) :=
  columnForall V (fun A U a => columnArgument V A U a → columnMarked V A U a)

theorem columnRead.bounds (G : SharpEMDecoder V) :
    ∃ L n e r i j, Program V G.P L n e r ∧ V.mem i L ∧ V.mem j L ∧
      columnRead G L e i (columnSubset V) ∧ columnRead G L e j (columnSuperset V) := by
  obtain ⟨L,n,e,r,pr,h,h₀⟩ := columnRead.mark G
  have z := V.laws.infinity.1.1
  have w := V.laws.infinity.1.2 _ z
  obtain ⟨f,g,a,k,row⟩ := pr.addAtom (by decide) (by decide) (emCompiler_sharp_mem_mask V) z w
  have b : columnRead G (V.succ n) f n (columnArgument V) := by
    intro H m F R ext more A U C E S t fr tm
    exact ext.membership pr.bound z w (more.row (selfSucc _ _) row) fr tm
  obtain ⟨_,_,a₁,k₁,r₁⟩ := columnRead.imp a (k.sub _ h) (selfSucc _ _) (h₀.keep k) b
  obtain ⟨_,_,a₂,k₂,r₂⟩ := columnRead.all a₁ (selfSucc _ _) r₁
  have m := k₁.trans k₂
  obtain ⟨_,_,a₃,k₃,r₃⟩ := columnRead.imp a₂ (m.sub _ (selfSucc _ _))
    ((k.trans m).sub _ h) (b.keep m) (h₀.keep (k.trans m))
  obtain ⟨_,_,a₄,k₄,r₄⟩ := columnRead.all a₃ (selfSucc _ _) r₃
  exact ⟨_,_,_,_,_,_,a₄,(k₃.trans k₄).sub _ (selfSucc _ _),selfSucc _ _,
    r₂.keep (k₃.trans k₄),r₄⟩

end IU13B2.Dyadic.InternalTree.Loom
