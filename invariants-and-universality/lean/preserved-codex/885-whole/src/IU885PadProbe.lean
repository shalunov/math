import IU885Simulation
/-! Register code for querying the padded tape through its unpadded
version and conversely. A fresh register is zero on entry and on exit. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open Column Machine
variable {p P n m a b c d i j x y r X Y Z U V : M}

variable {k s t : M}

def Reply (a b c i k P : M) (F : Column.Index M → Column.Index M) :=
  ∀ X u r (x : Column.Index M), At P X u a r → edge r i x.val → edge r k ∅ₘ →
  (x.val ∈ₘ X → ∃ s, At P X u b s ∧ Change r s i (F x).val) ∧
  (¬x.val ∈ₘ X → ∃ s, At P X u c s ∧ Change r s i (F x).val)

theorem reply (e : PairOK i k) (a : M) (hb : b ∈ₘ ωₘ) (hc : c ∈ₘ ωₘ)
    (F : Column.Index M → Column.Index M) (f : ∀ d l, d ∈ₘ ωₘ → l ∈ₘ ωₘ →
      Build d (fun P => ∀ x : Column.Index M, Do P d l i k x.val (F x).val)) :
    Build a (fun P => Reply a b c i k P F) := by
  refine fork (L:=fun j m P => CodeAt P a (num 4) i j m)
    (T:=fun j P => ∀ x : Column.Index M, Do P j b i k x.val (F x).val)
    (V:=fun j P => ∀ x : Column.Index M, Do P j c i k x.val (F x).val)
    (fun _ _ j m => Machine.code (num_lt (by decide : 4 < 5)) e.1 j m a)
    (fun j h => f j b h hb) (fun j h => f j c h hc) ?_
  intro j m hj hm P h v w X u r x l t z
  exact ⟨fun p => v x X u r (l.ask h hj t (.inl ⟨p,rfl⟩)) t z,
    fun p => w x X u r (l.ask h hm t (.inr ⟨p,rfl⟩)) t z⟩

theorem returned (h : Regs r) (v : edge r i x) (t : Change r s i y)
    (a : ∃ q, At P X j b q ∧ Change s q i x) : At P X j b r := by
  obtain ⟨q,l,k⟩ := a
  exact (change_eq h l.info.2 v (changed t k)).symm ▸ l

theorem padded_probe (d : Interleave ∅ₘ Y X) : Probes Y X := by
  intro k a b c i ha hb hc e
  refine fork (L:=fun j m P => Pop P a j m i k)
    (T:=fun j P => Push P j c i k false)
    (V:=fun m P => Reply m b c i k P (push true))
    (fun _ _ j m => pop_emit e ha j m) (fun _ j => push_emit e j hc false)
    (fun m _ => reply e m hb hc (push true) (fun _ _ l r => push_emit e l r true)) ?_
  intro j m _ _ P h v w u r z l t g
  let x : Column.Index M := ⟨z,(l.info.2.val t).2⟩
  obtain ⟨b',y,q⟩ := Column.split x
  have eq : z = (push b' y).val := congrArg Subtype.val q
  rw [eq] at t ⊢
  obtain ⟨s,n,c'⟩ := h b' y Y u r l t g
  have kk := c'.2 _ _ (Ne.symm e.2.2) g
  cases b'
  · exact ⟨fun t' => (zero _ ((read_even d y).mp t')).elim,
      fun _ => returned l.info.2 t c' (v y Y u s n c'.1 kk)⟩
  have o := w Y u s y n c'.1 kk
  rw [read_odd d y]
  exact ⟨fun a => returned l.info.2 t c' (o.1 a),fun a => returned l.info.2 t c' (o.2 a)⟩

theorem plain_probe (d : Interleave ∅ₘ Y X) : Probes X Y := by
  intro k a b c i ha hb hc e
  refine link (L:=fun j P => Push P a j i k true)
    (R:=fun j P => Reply j b c i k P Column.half)
    (fun _ j => push_emit e ha j true)
    (fun j _ => reply e j hb hc Column.half ?_) ?_
  · intro m n hm hn
    apply (pop_emit e hm hn hn).map
    intro P v x
    obtain ⟨b',y,rfl⟩ := Column.split x
    have q := push_inj (rebuild (push b' y))
    rw [←q.2]
    cases b'
    · exact v false y
    exact v true y
  intro j _ P h w u r z l t g
  let x : Column.Index M := ⟨z,(l.info.2.val t).2⟩
  obtain ⟨s,n,c'⟩ := h x X u r l t g
  have o := w X u s (push true x) n c'.1 (c'.2 _ _ (Ne.symm e.2.2) g)
  have q := push_inj (rebuild (push true x))
  rw [←q.2,read_odd d x] at o
  exact ⟨fun a => returned l.info.2 t c' (o.1 a),fun a => returned l.info.2 t c' (o.2 a)⟩
