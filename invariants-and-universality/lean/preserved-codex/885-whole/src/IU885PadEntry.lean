import IU885PadProbe
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open Column Machine
variable {p P n m a b c d i j x y r X Y Z U V : M}


theorem load_changed {s : M} (t : Init i r) (u : Change r s ∅ₘ j)
    (v : At P X i (num 1) s) : Loaded P X i j := by
  intro q m a
  have z : Init j s := ⟨u.1,fun y k l => u.2 _ _ l (t.2 _ k l)⟩
  have e : q = s := by
    apply graph_same m v.info.2
    intro w b h
    by_cases f : w = ∅ₘ
    · subst w
      exact (m.2.2 _ _ _ a.1 h) ▸ z.1
    have k := (m.val h).1
    exact (m.2.2 _ _ _ (a.2 _ k f) h) ▸ z.2 _ k f
  exact e.symm ▸ v

theorem odd_load (X : M) :
    Build ∅ₘ (fun P => ∀ y : Column.Index M, Loaded P X y.val (push true y).val) := by
  have e : PairOK (∅ₘ : M) (num 1) := ⟨zero_nat,num_nat 1,num_ne (by decide : 0 < 1)⟩
  apply (push_emit e zero_nat (num_nat 1) true).map
  intro P h y
  obtain ⟨r,m,a⟩ := initial_regs _ y.property
  obtain ⟨s,v,u⟩ := h y X _ r (At.start m a) a.1 (a.2 _ e.2.1 (Ne.symm e.2.2))
  exact load_changed a u v

def Unpad (X P : M) := ∀ y : Column.Index M,
  Runs P X (push false y).val ∅ₘ ∧ Loaded P X (push true y).val y.val

theorem unpad (X : M) : Build ∅ₘ (Unpad X) := by
  have e : PairOK (∅ₘ : M) (num 1) := ⟨zero_nat,num_nat 1,num_ne (by decide : 0 < 1)⟩
  refine link (L:=fun m P => Pop P ∅ₘ m (num 1) ∅ₘ (num 1))
    (R:=fun m P => CodeAt P m ∅ₘ ∅ₘ ∅ₘ ∅ₘ)
    (fun _ k => pop_emit e zero_nat k (num_nat 1))
    (fun m _ => Machine.code (num_lt (by decide : 0 < 5)) zero_nat zero_nat zero_nat m) ?_
  intro m _ P h t y
  constructor
  · obtain ⟨r,l,a⟩ := initial_regs _ (push false y).property
    obtain ⟨s,v,_⟩ := h false y X _ r (At.start l a) a.1 (a.2 _ e.2.1 (Ne.symm e.2.2))
    exact v.finish t
  obtain ⟨r,l,a⟩ := initial_regs _ (push true y).property
  obtain ⟨s,v,w⟩ := h true y X _ r (At.start l a) a.1 (a.2 _ e.2.1 (Ne.symm e.2.2))
  exact load_changed a w v
