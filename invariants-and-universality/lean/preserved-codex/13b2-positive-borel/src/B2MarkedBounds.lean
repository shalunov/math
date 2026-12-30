import B2MarkedRetain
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

theorem columnBody.guard_rows (p : Program V G.P L n e r) :
    ∃ H m f g i j, Program V G.P H m f g ∧ Keeps V L e H f ∧ V.mem i H ∧ V.mem j H ∧
      columnRead G H f i (columnSubset V) ∧ columnRead G H f j (columnSuperset V) := by
  obtain ⟨_,_,pr,h,h₀⟩ := columnRead.append_mark p
  have z := V.laws.infinity.1.1
  have w := V.laws.infinity.1.2 _ z
  obtain ⟨f,g,a,k,row⟩ := pr.addAtom (by decide) (by decide) (emCompiler_sharp_mem_mask V) z w
  have b : columnRead G (V.succ (V.succ n)) f (V.succ n) (columnArgument V) := by
    intro H m F R ext more A U C E S t fr tm
    exact ext.membership pr.bound z w (more.row (selfSucc _ _) row) fr tm
  have x := k.sub _ (selfSucc _ _)
  obtain ⟨_,_,a₁,k₁,r₁⟩ := columnRead.imp a x (selfSucc _ _) (h₀.keep k) b
  obtain ⟨_,_,a₂,k₂,r₂⟩ := columnRead.all a₁ (selfSucc _ _) r₁
  have m := k₁.trans k₂
  obtain ⟨_,_,a₃,k₃,r₃⟩ := columnRead.imp a₂ (m.sub _ (selfSucc _ _))
    (m.sub _ x) (b.keep m) (h₀.keep (k.trans m))
  obtain ⟨_,_,a₄,k₄,r₄⟩ := columnRead.all a₃ (selfSucc _ _) r₃
  have v := k₃.trans k₄
  exact ⟨_,_,_,_,_,_,a₄,(h.trans k).trans (m.trans v),v.sub _ (selfSucc _ _),selfSucc _ _,
    r₂.keep v,r₄⟩

end IU13B2.Dyadic.InternalTree.Loom
