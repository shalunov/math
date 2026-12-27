import IU885BlockSplit

/-! Any internal sequence of successive block tests gives an actual
continuous map respecting the original E₀, by evaluation in M. -/
namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind Transfer
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {Q p S R F G A m n i x y z D : M}

theorem iter_lower (u : MapOn S ωₘ ωₘ) (t : ∀ a b, edge S a b → a ∈ₘ b)
    (f : Iter ∅ₘ S F) (e : edge F i m) : Sub i m := by
  suffices l : ∀ i, i ∈ₘ ωₘ → ∀ m, edge F i m → Sub i m from l i (f.1.val e).1 m e
  refine omega_induction (fun i => ∀ m, edge F i m → Sub i m)
    (by iu884_formula) (fun _ _ => empty_sub _) ?_
  intro i k ih j r
  obtain ⟨m,h⟩ := f.1.2.1 i k
  obtain ⟨n,v⟩ := u.2.1 m (f.1.val h).2
  obtain rfl := f.1.2.2 _ _ _ r (f.next k h v)
  intro a d
  rcases (mem_succ _ _).mp d with l|l
  · exact nat_trans _ (u.val v).2 _ (t _ _ v) _ (ih _ h _ l)
  · exact l.symm ▸ (show i ∈ₘ j from by
      rcases nat_compare _ k _ (f.1.val h).2 with b|b|b
      · exact nat_trans _ (u.val v).2 _ (t _ _ v) _ b
      · exact b.symm ▸ t _ _ v
      · exact (mem_irrefl _ (ih _ h _ b)).elim)

def BlockSequence (R : M) := MapOn R ωₘ (power (power ωₘ)) ∧
  ∀ i A, edge R i A → ∃ m n D, Sub i m ∧ n ∈ₘ ωₘ ∧ Span m n D A

def ReadBlocks (R x y : M) := ∀ i, i ∈ₘ y ↔ ∃ A, edge R i A ∧ x ∈ₘ A

theorem BlockSequence.graph (h : BlockSequence R) :
    ∃ G, MapOn G (power ωₘ) (power ωₘ) ∧ ∀ x y, edge G x y → ReadBlocks R x y := by
  obtain ⟨G,a,b⟩ := graph_of (a:=power ωₘ) (b:=power ωₘ) (ReadBlocks R) (by iu884_formula)
    (by
      intro x _
      obtain ⟨y,j⟩ := separation ωₘ (fun i => ∃ A, edge R i A ∧ x ∈ₘ A) (by iu884_formula)
      exact ⟨y,power_spec.mpr (fun _ k => ((j _).mp k).1),fun i => (j _).trans
        (and_iff_right_of_imp (fun ⟨_,e,_⟩ => (h.1.val e).1))⟩)
    (fun _ _ _ _ a b => ZF.ext fun i => (a i).trans (b i).symm)
  exact ⟨G,a,fun _ _ e => ((b _ _).mp e).2⟩

theorem BlockSequence.bit (h : BlockSequence R) (r : ReadBlocks R x y)
    (e : edge R i A) : i ∈ₘ y ↔ x ∈ₘ A := by
  rw [r]
  exact ⟨fun ⟨_,j,l⟩ => h.1.2.2 _ _ _ j e ▸ l,fun l => ⟨A,e,l⟩⟩

theorem Span.fixed (s : Span m n D A) (t : Tape x) (u : Tape y)
    (k : ∀ i, i ∈ₘ n → ¬i ∈ₘ m → (i ∈ₘ x ↔ i ∈ₘ y)) : x ∈ₘ A ↔ y ∈ₘ A := by
  rw [s,s,and_iff_right t,and_iff_right u]
  exact ⟨fun ⟨r,j,v⟩ => ⟨r,j,fun i a b => (v i a b).trans (k i a b)⟩,
    fun ⟨r,j,v⟩ => ⟨r,j,fun i a b => (v i a b).trans (k i a b).symm⟩⟩

theorem BlockSequence.continuous (h : BlockSequence R) (g : MapOn G (power ωₘ) (power ωₘ))
    (u : ∀ x y, edge G x y → ReadBlocks R x y) : ContinuousBits G (power ωₘ) := by
  intro x hx i hi
  obtain ⟨A,e⟩ := h.1.2.1 _ hi
  obtain ⟨m,n,D,_,k,s⟩ := h.2 i A e
  have l (x : M) (a : x ∈ₘ power ωₘ) : Bit G i x ↔ x ∈ₘ A := by
    obtain ⟨r,j⟩ := g.2.1 x a
    exact ⟨fun ⟨_,p,t⟩ => (h.bit (u _ _ p) e).mp t,
      fun t => ⟨r,j,(h.bit (u _ _ j) e).mpr t⟩⟩
  exact ⟨n,k,fun y hy a => (l _ hx).trans ((s.fixed (power_spec.mp hx) (power_spec.mp hy)
    (fun _ b _ => a _ b)).trans (l _ hy).symm)⟩

theorem BlockSequence.ezero (h : BlockSequence R) (g : MapOn G (power ωₘ) (power ωₘ))
    (u : ∀ x y, edge G x y → ReadBlocks R x y)
    {r s : M} (a : edge G x r) (b : edge G y s) (k : EZero x y) : EZero r s := by
  obtain ⟨j,hj,l⟩ := k
  refine ⟨j,hj,fun i hi v => ?_⟩
  obtain ⟨A,e⟩ := h.1.2.1 _ hi
  obtain ⟨m,n,D,p,t,w⟩ := h.2 _ _ e
  have q := sub_trans ((nat_le hj hi).mpr v) p
  exact (h.bit (u _ _ a) e).trans ((w.fixed (power_spec.mp (g.val a).1)
    (power_spec.mp (g.val b).1) (fun i x' y' => l _ (nat_sub _ t _ x')
      (fun i' => y' (q _ i')))).trans (h.bit (u _ _ b) e).symm)
end InvariantsUniversality.Internal884.Q885
