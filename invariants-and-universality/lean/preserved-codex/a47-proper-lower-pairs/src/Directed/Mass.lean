import Directed.Prefixes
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


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

def tally (g : Arithmetic M) (n : N M) (U : N M → Prop) :=
  count (fun w => Word g n w ∧ U w)

variable {E F : N M → Prop}

theorem tally_card (g : Arithmetic M) (n : N M) (d : LocalPred M E) :
    Card (fun w => Word g n w ∧ E w) (tally g n E) := by
  obtain ⟨b,r⟩ := word_bound g n
  exact counted (fun w => (wordD g n w).and (d w)) ⟨b,fun _ t => r _ t.1⟩

theorem tally_sum (g : Arithmetic M) (n : N M) (d : LocalPred M E) :
    count (Word g n) = plus (tally g n E) (tally g n (fun i => ¬ E i)) := by
  have a := tally_card g n d
  have b := tally_card (E:=fun i => ¬ E i) g n (fun w => (d w).neg)
  apply Card.value (a.add b (fun _ p q => q.2 p.2) _)
  intro w
  exact ⟨fun p => (Classical.em (E w)).imp (fun h => ⟨p,h⟩) (fun h => ⟨p,h⟩),
    fun h => h.elim And.left And.left⟩

structure Reorder (g : Arithmetic M) (n : N M) (f : Fn M) : Prop where
  internal : Inside f
  into : ∀ w, Word g n w → Word g n (f w)
  inj : ∀ w v, Word g n w → Word g n v → f w = f v → w = v

theorem Reorder.preserve (s : Reorder g n f) (d : LocalPred M E) :
    tally g n (fun w => E (f w)) = tally g n E := by
  have a : LocalPred M (fun w => E (f w)) := fun w => d ((FnV.fixed s.internal).call w)
  have x := (tally_card g n a).le (tally_card g n d) s.internal
    (fun _ t => ⟨s.into _ t.1,t.2⟩) (fun i j p q => s.inj i j p.1 q.1)
  have y := (tally_card (E:=fun w => ¬ E (f w)) g n (fun w => (a w).neg)).le
    (tally_card (E:=fun w => ¬ E w) g n (fun w => (d w).neg)) s.internal
      (fun _ t => ⟨s.into _ t.1,t.2⟩) (fun i j p q => s.inj i j p.1 q.1)
  have z := (tally_sum (E:=fun w => E (f w)) g n a).symm.trans (tally_sum g n d)
  apply anti x
  have v := ll (monoR (tally g n E) y) (.inl z.symm)
  rw [comm (tally g n E),comm (tally g n (fun w => E (f w)))] at v
  exact drop_add v

theorem Reorder.onto (s : Reorder g n f) (a : Word g n w) :
    ∃ i, Word g n i ∧ f i = w := by
  have h : LocalPred M (fun i => i = w) := fun i => i.eq (Num.const _)
  have p := s.preserve (E:=fun i => i = w) h
  have v : Card (fun i => Word g n i ∧ i = w) 1 :=
    Card.one (fun i => ⟨And.right,by rintro rfl;exact ⟨a,rfl⟩⟩)
  apply Classical.byContradiction
  intro e
  have z : Card (fun i => Word g n i ∧ f i = w) 0 :=
    Card.zero (fun i q => e ⟨i,q⟩)
  exact nz (v.value.symm.trans (p.symm.trans z.value))

end Product

end Directed
