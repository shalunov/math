import LoomOldCommand
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

theorem entry_up (e : Inclusion V E) (d : Grid V π) (w : Triple W x) (m : Numbering V B k)
    (a : Entry V V.omega (C V) V.empty V.one π k x r) :
    Entry E E.omega (C E) E.empty E.one (e.j π) (e.j k) (e.j x) (e.j r) := by
  obtain ⟨p,s,H,v,h,_,rfl⟩ := split_triple W w
  obtain ⟨y,_,_,_,_,l,t,c⟩ := a
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t
  exact ⟨old_real e y,_,_,_,_,e.ordered _ _,e.ordered _ _,commands_up e d v h m c⟩

theorem evaluate_entry (d : Entry V V.omega (C V) V.empty V.one π k x r)
    (t₀ : V.mem t (C V)) :
    Lookup V V.omega (C V) k x t ↔ Execute V V.omega V.empty V.one π r t := by
  obtain ⟨_,_,_,_,_,rfl,rfl,c⟩ := d
  exact (lookup_iff _ _ _ _ _ _).trans (execute c t₀).symm

theorem lights (m : LibraryOf V V.omega (C V) V.empty V.one π k Q F)
    (v : V.mem x Q) :
    ∃ r, Entry V V.omega (C V) V.empty V.one π k x r ∧
      ∀ i, V.mem i r ↔ Rise.Light V F x i := by
  obtain ⟨r,b,a⟩ := m.1 _ v
  exact ⟨_,a,fun i => ⟨fun l => ⟨_,b,l⟩,fun ⟨_,z,t⟩ => m.2 _ _ _ v z b ▸ t⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
