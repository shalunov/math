import Iteration16410
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U g x : V.obj}

/-- Build the literal internal quantifier assignment update. Unlike
Lean's metalevel push, the result is a set-coded graph on the model's
entire internal omega. -/
theorem sharp_internal_push (hx : V.mem x U) (hg : V.Map g V.omega U) :
    ∃ f, V.Map f V.omega U ∧ V.app f V.empty = x ∧
      ∀ n, V.mem n V.omega → V.app f (V.succ n) = V.app g n := by
  let R (n y : V.obj) := (n = V.empty ∧ y = x) ∨
    ∃ m, V.mem m V.omega ∧ n = V.succ m ∧ V.atPair g m y
  obtain ⟨f,rf⟩ := V.relate V.omega U (push V.empty (push x (push V.omega (V.env g))))
    (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨
      ∃ m, V.mem m (s 4) ∧ s 0 = V.succ m ∧ V.atPair (s 5) m (s 1))
    (by repeat first | apply D.atom | apply D.equal | apply D.atPair |
      apply D.succEq | apply D.both | apply D.either | apply D.some)
  change V.Rel V.omega U f R at rf
  have zero (y : V.obj) (h : R V.empty y) : y = x := by
    rcases h with ⟨_,e⟩|⟨m,_,e,_⟩
    · exact e
    · exact (V.succ_ne m e.symm).elim
  have succ (n y : V.obj) (hn : V.mem n V.omega) (h : R (V.succ n) y) :
      y = V.app g n := by
    rcases h with ⟨e,_⟩|⟨m,hm,e,r⟩
    · exact (V.succ_ne n e).elim
    · have eq := V.succ_inj hn hm e
      exact (map_at hg (eq.symm ▸ r)).symm
  have total (n : V.obj) (hn : V.mem n V.omega) :
      ∃ y, V.mem y U ∧ R n y ∧ ∀ z, V.mem z U → R n z → z = y := by
    rcases V.pred n hn with rfl|⟨m,hm,rfl⟩
    · exact ⟨x,hx,.inl ⟨rfl,rfl⟩,fun y _ h => zero y h⟩
    · exact ⟨V.app g m,(hg.2 _ hm).1,.inr ⟨m,hm,rfl,(hg.2 _ hm).2⟩,
        fun y _ h => succ m y hm h⟩
  obtain ⟨hf,h⟩ := rf.map total
  exact ⟨f,hf,zero _ (h _ V.laws.infinity.1.1),fun n hn =>
    succ n _ hn (h _ (V.laws.infinity.1.2 _ hn))⟩

end IU13B2.Dyadic.InternalTree.Loom
