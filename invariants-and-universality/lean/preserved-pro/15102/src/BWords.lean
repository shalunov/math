import BSystem
import BHD

/-! Countably many polynomial expressions for each fixed number of block
labels. The labels themselves are real parameters. -/
namespace Blocks.System
open Cardinal Table
variable {k D I : Type} [Field k] [AddCommGroup D] [Module k D]
  {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}
  {P : I → Sheet k D ℝ ℕ} (A : System P lie T n)

abbrev Params (m : ℕ) := Fin m → ℝ
def param (m : ℕ) (j : Fin m × ℕ) (v : Params m) : A.E.V := A.g (v j.1,j.2)
abbrev Words (m : ℕ) := hull (piMul A.E.op (Params m)) (A.param m)
abbrev vmul (m : ℕ) := Table.prod (piMul A.E.op (Params m)) (A.param m)
abbrev varW (m : ℕ) := Table.label (piMul A.E.op (Params m)) (A.param m)

theorem wgen (m : ℕ) : Width.AlgGenerates (A.vmul m) (A.varW m) := Table.generates _ _

theorem count_words [Countable k] (m : ℕ) : Countable (A.Words m) :=
  mk_le_aleph0_iff.mp (gen_card (A.wgen m) le_rfl (mk_le_aleph0_iff.mpr inferInstance)
    (mk_le_aleph0_iff.mpr inferInstance))

variable {m l : ℕ}

def atV (v : Params m) : A.Words m →ₗ[k] A.E.V :=
  (LinearMap.proj v).comp (A.Words m).subtype

theorem atV_mul (v : Params m) (x y : A.Words m) :
    A.atV v (A.vmul m x y) = A.E.op (A.atV v x) (A.atV v y) := rfl

theorem atV_word (v : Params m) (r : ℕ) (w : Fin (r+1) → Fin m × ℕ) :
    A.atV v (word (A.vmul m) r (A.varW m ∘ w)) =
      word A.E.op r (A.g ∘ fun j => (v (w j).1,(w j).2)) :=
  map_word (A.atV v) (A.atV_mul v) r _

theorem wmodel (m : ℕ) : Models lie T (A.vmul m) :=
  models_of_separating A.model (A.atV (m := m)) A.atV_mul
    (fun _ _ h => Subtype.ext (funext h))

theorem renameW (f : Fin m → Fin l) (x : A.Words m) :
    ∃ y : A.Words l, ∀ v, A.atV v y = A.atV (v ∘ f) x := by
  refine A.wgen m (fun z => ∃ y : A.Words l, ∀ v, A.atV v y = A.atV (v ∘ f) z)
    ⟨0,by simp⟩ (fun j => ⟨A.varW l (f j.1,j.2),fun _ => rfl⟩) ?_ ?_ ?_ x
  · rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun v => by rw [map_add,map_add,ha,hb]⟩
  · rintro c x ⟨a,ha⟩
    exact ⟨c • a,fun v => by rw [map_smul,map_smul,ha]⟩
  · rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨A.vmul l a b,fun v => by rw [atV_mul,atV_mul,ha,hb]⟩

theorem projectW (s : Set ℝ) (v : Params m) (w : Params l)
    (h : Set.range v ∩ s ⊆ Set.range w) (x : A.Words m) :
    ∃ y : A.Words l, A.atV w y = retain A.gen A.del s (A.atV v x) := by
  refine A.wgen m (fun z => ∃ y : A.Words l, A.atV w y = retain A.gen A.del s (A.atV v z))
    ⟨0,by simp⟩ ?_ ?_ ?_ ?_ x
  · intro j
    change ∃ y : A.Words l, A.atV w y = retain A.gen A.del s (A.g (v j.1,j.2))
    by_cases hj : v j.1 ∈ s
    · obtain ⟨i,hi⟩ := h ⟨Set.mem_range_self _,hj⟩
      rw [retain_keep A.gen A.del s _ hj]
      exact ⟨A.varW l (i,j.2),congrArg (fun t => A.g (t,j.2)) hi⟩
    · exact ⟨0, (map_zero _).trans (retain_kill A.gen A.del s _ hj).symm⟩
  · rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [map_add,map_add,map_add,ha,hb]⟩
  · rintro c x ⟨a,ha⟩
    exact ⟨c • a,by rw [map_smul,map_smul,map_smul,ha]⟩
  · rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨A.vmul l a b,by rw [atV_mul,atV_mul,retain_mul,ha,hb]⟩

theorem cut_eq (s t : Set ℝ) (v : Params m) (h : ∀ i, v i ∈ s ↔ v i ∈ t) (x : A.Words m) :
    retain A.gen A.del s (A.atV v x) = retain A.gen A.del t (A.atV v x) := by
  refine A.wgen m (fun z => retain A.gen A.del s (A.atV v z) =
    retain A.gen A.del t (A.atV v z)) (by simp) ?_ ?_ ?_ ?_ x
  · intro j
    change retain A.gen A.del s (A.g (v j.1,j.2)) = retain A.gen A.del t (A.g (v j.1,j.2))
    by_cases hj : v j.1 ∈ s
    · exact (retain_keep A.gen A.del s _ hj).trans (retain_keep A.gen A.del t _ ((h _).mp hj)).symm
    · exact (retain_kill A.gen A.del s _ hj).trans
        (retain_kill A.gen A.del t _ (mt (h _).mpr hj)).symm
  · intro x y hx hy
    simp only [map_add,hx,hy]
  · intro r x hx
    simp only [map_smul,hx]
  · intro x y hx hy
    simp only [atV_mul,retain_mul,hx,hy]

theorem supported (v : Params m) (x : A.Words m) :
    retain A.gen A.del (Set.range v) (A.atV v x) = A.atV v x := by
  refine A.wgen m (fun z => retain A.gen A.del (Set.range v) (A.atV v z) =
    A.atV v z) (by simp) ?_ ?_ ?_ ?_ x
  · exact fun j => retain_keep A.gen A.del _ (v j.1,j.2) (Set.mem_range_self _)
  · intro x y hx hy
    simp only [map_add,hx,hy]
  · intro r x hx
    simp only [map_smul,hx]
  · intro x y hx hy
    simp only [atV_mul,retain_mul,hx,hy]

end Blocks.System
