import IU632Pattern

/-! Decompose an ordered injection (k+1) → (n+1) into its value j at
k and an ordered injection k → n, exchanging j and n on the prefix. -/
open IU16410 IU823FO
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ.Factorial
open Classical
universe u
variable {M : Model.{u}} {n k : N M} {j x y u v : M.obj}
set_option maxHeartbeats 800000

def swap (n : N M) (j z : M.obj) := if z = n.v then j else if z = j then n.v else z

theorem v_swap {Γ : Type u} {A : Ctx M Γ} {a b : Γ → M.obj}
    (n : N M) (ha : V A a) (hb : V A b) :
    V A (fun t => swap n (a t) (b t)) :=
  V.ite (hb.eq (V.const _)) ha (V.ite (hb.eq ha) (V.const _) hb)

theorem swap_swap (n : N M) (j z : M.obj) : swap n j (swap n j z) = z := by
  by_cases e : z = n.v
  · subst z
    by_cases h : j = n.v <;> simp [swap,h]
  by_cases d : z = j
  · subst z
    simp [swap,e]
  simp [swap,e,d]

theorem swap_inj (e : swap n j x = swap n j y) : x = y :=
  (swap_swap n j x).symm.trans ((congrArg (swap n j) e).trans (swap_swap n j y))

theorem swap_out (j : M.obj) (hx : M.mem x n.v) :
    M.mem (swap n j x) (S n).v ∧ swap n j x ≠ j := by
  have ne : x ≠ n.v := fun e => mem_irrefl _ _ (e ▸ hx)
  rw [swap,ite_eq_right ne]
  split
  next e => exact ⟨(mem_succ _ _ _).mpr (.inr rfl),fun h => ne (e.trans h.symm)⟩
  next e => exact ⟨(mem_succ _ _ _).mpr (.inl hx),e⟩

theorem swap_in (hj : M.mem j (S n).v) (hx : M.mem x (S n).v) (ne : x ≠ j) :
    M.mem (swap n j x) n.v := by
  rw [swap,ite_eq_right ne]
  split
  next e => exact ((mem_succ M n.v _).mp hj).resolve_right fun h => ne (e.trans h.symm)
  next e => exact ((mem_succ M n.v _).mp hx).resolve_right e

def Link (n k : N M) (j u v : M.obj) :=
  read M v k.v = j ∧ ∀ i, M.mem i k.v → read M v i = swap n j (read M u i)

theorem forward (hj : M.mem j (S n).v) (hu : InjTuple M k n.v u) :
    ∃ v, InjTuple M (S k) (S n).v v ∧ Link n k j u v := by
  let f := fun i => if i = k.v then j else swap n j (read M u i)
  have d : V (base M) f :=
    V.ite ((V.root M).eq (V.const _)) (V.const j)
      (v_swap n (V.const j) ((V.const u).rd (V.root M)))
  have r : Slot M k n.v u := hu.1
  have old (i) (hi : M.mem i k.v) : f i = swap n j (read M u i) :=
    ite_eq_right (show i ≠ k.v from fun e => mem_irrefl _ _ (e ▸ hi))
  have last : f k.v = j := ite_eq_left rfl
  have m (i) (hi : M.mem i (S k).v) : M.mem (f i) (S n).v := by
    rcases (mem_succ _ _ _).mp hi with e|rfl
    · rw [old _ e]; exact (swap_out j (r.entry e).1).1
    · rwa [last]
  obtain ⟨v,hv,p⟩ := graph_exists_on (S k).v (B:=fun z => M.mem z (S n).v) d m
  have e i hi := read_spec hv (p i hi)
  refine ⟨v,⟨hv,?_⟩,(e _ (next k)).trans last,fun i hi =>
    (e _ ((mem_succ _ _ _).mpr (.inl hi))).trans (old i hi)⟩
  intro a b ha hb eq
  rw [e _ ha,e _ hb] at eq
  rcases (mem_succ _ _ _).mp ha with a'|rfl <;>
    rcases (mem_succ _ _ _).mp hb with b'|rfl
  · rw [old _ a',old _ b'] at eq
    exact hu.2 _ _ a' b' (swap_inj eq)
  · rw [old _ a',last] at eq
    exact ((swap_out j (r.entry a').1).2 eq).elim
  · rw [last,old _ b'] at eq
    exact ((swap_out j (r.entry b').1).2 eq.symm).elim
  · rfl

theorem backward (hv : InjTuple M (S k) (S n).v v) :
    M.mem (read M v k.v) (S n).v ∧ ∃ u, InjTuple M k n.v u ∧ Link n k (read M v k.v) u v := by
  let j := read M v k.v
  have r : Slot M (S k) (S n).v v := hv.1
  have hj : M.mem j (S n).v := (r.entry (next k)).1
  let f := fun i => swap n j (read M v i)
  have d : V (base M) f := v_swap n (V.const j) ((V.const v).rd (V.root M))
  have sub (i) (hi : M.mem i k.v) : M.mem i (S k).v := (mem_succ _ _ _).mpr (.inl hi)
  have m (i) (hi : M.mem i k.v) : M.mem (f i) n.v := by
    apply swap_in hj (r.entry (sub i hi)).1
    intro e
    have h := hv.2 _ _ (sub i hi) (next k) e
    exact mem_irrefl _ _ (h ▸ hi)
  obtain ⟨u,hu,p⟩ := graph_exists_on k.v (B:=fun z => M.mem z n.v) d m
  have e i hi := read_spec hu (p i hi)
  refine ⟨hj,u,⟨hu,?_⟩,rfl,?_⟩
  · intro a b ha hb eq
    rw [e _ ha,e _ hb] at eq
    exact hv.2 _ _ (sub _ ha) (sub _ hb) (swap_inj eq)
  intro i hi
  rw [e _ hi]
  exact (swap_swap n j _).symm

theorem same_extension {w : M.obj} (hv : InjTuple M (S k) (S n).v v)
    (hw : InjTuple M (S k) (S n).v w) (a : Link n k j u v) (b : Link n k j u w) : v = w := by
  apply tuple_eq hv hw
  intro i hi
  rcases (mem_succ _ _ _).mp hi with h|rfl
  · exact (a.2 i h).trans (b.2 i h).symm
  · exact a.1.trans b.1.symm

theorem same_prefix {w : M.obj} (hu : InjTuple M k n.v u)
    (hw : InjTuple M k n.v w) (a : Link n k j u v) (b : Link n k j w v) : u = w :=
  tuple_eq hu hw fun i hi => swap_inj ((a.2 i hi).symm.trans (b.2 i hi))

end InvariantsUniversality.Chapter6.InternalJ.Factorial
