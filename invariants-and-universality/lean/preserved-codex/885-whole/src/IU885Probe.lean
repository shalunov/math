import IU885Guard
/-! Queries are replaced by blocks with two exits, with both exits returning
the unchanged register graph. The table and all labels are internal. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open Column Machine
variable {p P J K n m a b c d i j x y r X Y Z U V : M}

def Probe (X Y K a b c i P : M) := ∀ u r v, At P X u a r → edge r i v → edge r K ∅ₘ →
  (v ∈ₘ Y → At P X u b r) ∧ (¬v ∈ₘ Y → At P X u c r)

def Probes (X Y : M) := ∀ K a b c i, a ∈ₘ ωₘ → b ∈ₘ ωₘ → c ∈ₘ ωₘ → PairOK i K →
  Build a (Probe X Y K a b c i)

theorem simple_probe (X : M) : Probes X X := by
  intro K a b c i _ hb hc e'
  have hi := e'.1
  apply (Machine.code (num_lt (by decide : 4 < 5)) hi hb hc a).map
  exact fun _ l _ _ _ w e _ =>
    ⟨fun k => w.ask l hb e (.inl ⟨k,rfl⟩),fun k => w.ask l hc e (.inr ⟨k,rfl⟩)⟩

def Apart (X Y n : M) := ∀ v, v ∈ₘ ωₘ → v ≠ n → (v ∈ₘ X ↔ v ∈ₘ Y)

theorem alter_probe (k : n ∈ₘ ωₘ) (t : Apart X Y n) : Probes X Y := by
  intro K a b c i _ hb hc e'
  have hi := e'.1
  classical
  let z := if n ∈ₘ Y then b else c
  have hz : z ∈ₘ ωₘ := by unfold z; split <;> assumption
  refine link (L:=fun m P => Guard n a z m i P)
    (R:=fun m P => Probe X X K m b c i P)
    (fun _ j => guards _ k a z _ i hz j hi) (fun m km => simple_probe X K m b c i km hb hc e') ?_
  intro m _ P l v u r x w e t'
  obtain ⟨y,f⟩ := l X u r x w e
  by_cases d : x = n
  · subst x
    have l' := y rfl
    exact ⟨fun j => by simpa only [z,ite_eq_left j] using l',fun j => by simpa only [z,ite_eq_right j] using l'⟩
  have h := v u r x (f d) e t'
  rw [←t x (w.info.2.val e).2 d]
  exact h

def Line (X Y p K a P : M) := ∀ t i y z b u v, CodeAt p a t i y z →
  IsSucc a b → IsSucc y u → IsSucc z v →
    ((t ≠ num 4 ∧ CodeAt P b t i u v) ∨ (t = num 4 ∧ Probe X Y K b u v i P))

theorem emit_line (s : Source p n) (q : Probes X Y) (w' : Spare p J K) (k : a ∈ₘ n) :
    Build (succ a) (Line X Y p K a) := by
  obtain ⟨t,i,y,z,l,ht,hi,hy,hz⟩ := instruction_at s k
  by_cases e : t = num 4
  · apply (q K (succ a) _ _ i (next_nat (nat_sub _ s.1 _ k)) (next_nat hy) (next_nat hz)
      (w'.2.2.2 _ _ _ _ _ l).1).map
    intro P b t' i' y' z' v u w l' d f g
    obtain ⟨rfl,rfl,rfl,rfl⟩ := code_unique s.2.2.2 l l'
    rw [succ_eq d,succ_eq f,succ_eq g]
    exact .inr ⟨e,b⟩
  apply (Machine.code ht hi (next_nat hy) (next_nat hz) (succ a)).map
  intro P b t' i' y' z' v u w l' d f g
  obtain ⟨rfl,rfl,rfl,rfl⟩ := code_unique s.2.2.2 l l'
  rw [succ_eq d,succ_eq f,succ_eq g]
  exact .inl ⟨e,b⟩
