import IU885Extract
/-! A guard on an arbitrary internal numeral, preserving the register file.
Both continuations are genuine labels in the original machine. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open Column Machine
variable {p P n m a b c d i j x y r X Y Z U V : M}

def Guard (n a b c i P : M) := ∀ X u r v, At P X u a r → edge r i v →
  (v = n → At P X u b r) ∧ (v ≠ n → At P X u c r)

def Guards (n : M) := ∀ a b c i, b ∈ₘ ωₘ → c ∈ₘ ωₘ → i ∈ₘ ωₘ → Build a (Guard n a b c i)

theorem restore (w : At P X j a r) (e : edge r i (succ x))
    (k : Change r y i x) (l : At P X j b y) (t : CodeAt P b (num 2) i c c)
    (u : c ∈ₘ ωₘ) : At P X j c r := by
  obtain ⟨z,z',s⟩ := l.inc t u k.1
  exact (change_eq w.info.2 z'.info.2 e (changed k s)).symm ▸ z'

theorem check_zero (M : Type u) [lang.Structure M] [ZF M] : Guards (∅ₘ : M) := by
  intro a b c i hb hc hi
  refine link (L:=fun m P => CodeAt P a (num 3) i m b)
    (R:=fun m P => CodeAt P m (num 2) i c c)
    (fun _ k => dec_code hi k hb a) (fun m _ => inc_code hi hc m) ?_
  intro m hm P t l X u r v w e
  rcases nat_cases _ (w.info.2.val e).2 with rfl|⟨x,_,s⟩
  · exact ⟨fun _ => w.zero t hb e,fun f => (f rfl).elim⟩
  rw [succ_eq s] at e ⊢
  obtain ⟨y,k,z⟩ := w.dec t hm e
  exact ⟨fun f => (succ_ne_zero _ f).elim,fun _ => restore w e z k l hc⟩

theorem check_next (g : Guards n) : Guards (succ n) := by
  intro a b c i hb hc hi
  refine link (L:=fun m P => CodeAt P a (num 3) i m c)
    (R:=fun m P => ∀ X u r v, At P X u a r → edge r i (succ v) →
      ∀ y, At P X u m y → Change r y i v →
        (v = n → At P X u b r) ∧ (v ≠ n → At P X u c r))
    (fun _ k => dec_code hi k hc a) ?_ ?_
  · intro m _
    refine fork (L:=fun j k P => Guard n m j k i P)
      (T:=fun j P => CodeAt P j (num 2) i b b) (V:=fun k P => CodeAt P k (num 2) i c c)
      (fun _ _ hj hk => g _ _ _ _ hj hk hi) (fun j _ => inc_code hi hb j)
      (fun k _ => inc_code hi hc k) ?_
    intro j k _ _ P t l v X u r x w e y d q
    obtain ⟨yes,no⟩ := t X u y x d q.1
    exact ⟨fun z => restore w e q (yes z) l hb,fun z => restore w e q (no z) v hc⟩
  intro m hm P t l X u r v w e
  rcases nat_cases _ (w.info.2.val e).2 with rfl|⟨x,_,s⟩
  · exact ⟨fun f => (succ_ne_zero _ f.symm).elim,fun _ => w.zero t hc e⟩
  rw [succ_eq s] at e ⊢
  obtain ⟨y,k,z⟩ := w.dec t hm e
  have h := l X u r x w e y k z
  exact ⟨fun f => h.1 (succ_inj f),fun f => h.2 (fun v => f (congrArg succ v))⟩

theorem guards : ∀ n : M, n ∈ₘ ωₘ → Guards n :=
  omega_induction Guards (by iu884_formula) (check_zero M) (fun _ _ => check_next)
