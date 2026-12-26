import IU844Counterexample
import ICHistory
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
@[instance_reducible]
def donorStructure : IU842.L.Structure M := inferInstanceAs (L.Structure M)
attribute [local instance] donorStructure
variable {z o w c b C Y q f g m x y a t d h j n i s v p D X E U F K r A T B V k ρ τ ε : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3800000

open FirstOrder.Language in
theorem donorFormula {α : Type} (u v : α) {n : ℕ} (φ : IU842.L.Formula (Fin (n+2)))
    (p : Fin n → M) : PredD (fun l : α → M => φ.Realize (Fin.cons (l u) (Fin.cons (l v) p))) := by
  let F : L.Formula (Fin (n+2)) := φ
  let X := (Set.univ : Set M)
  let const : Fin n → (X ⊕ α) := fun i => .inl ⟨p i,Set.mem_univ _⟩
  let a : Fin (n+1) → (X ⊕ α) := Fin.cons (.inr v) const
  let b : Fin (n+2) → (X ⊕ α) := Fin.cons (.inr u) a
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨F.relabel b,Set.ext fun l => ?_⟩
  have eq : (Sum.elim (Subtype.val : X → M) l) ∘ b = Fin.cons (l u) (Fin.cons (l v) p) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp [b,a,const]
  simp only [Set.mem_ofPred_eq,Formula.realize_relabel]
  rw [eq]
  exact Iff.rfl

theorem ZF.donor (zf : ZF M) (ez : EmptySet z) (hw : Omega w) : IU842.ZF z w := by
  refine ⟨ez,⟨zf.zmem hw ez,?_⟩,?_,fun _ _ => zf.extSub,zf.pairing,zf.union,zf.power,?_,?_⟩
  · intro i iw
    obtain ⟨j,s,m⟩ := hw.1.2 i iw
    exact ⟨j,m,s⟩
  · intro a ha
    refine hw.2 a ⟨⟨z,ez,ha.1⟩,?_⟩
    intro i ia
    obtain ⟨j,m,s⟩ := ha.2 i ia
    exact ⟨j,s,m⟩
  · intro a ne
    apply zf.foundation
    exact Classical.byContradiction (fun h => ne (zf.emptyUnique (fun x hx => h ⟨x,hx⟩) ez))
  · intro n φ p a
    exact ⟨zf.sep _ a (donorFormula 0 0 φ p),zf.collect _ a (donorFormula 0 1 φ p)⟩

theorem Maps.fn {P Q : M → Prop} (mf : Maps f X Y)
    (sx : ∀ i, i ∈ᵐ X ↔ P i) (sy : ∀ j, j ∈ᵐ Y ↔ Q j) : IU842.fn f P Q := by
  constructor
  · intro t tf
    obtain ⟨i,j,ix,o⟩ := mf.1.1 t tf
    exact ⟨i,j,(sx i).1 ix,(sy j).1 (mf.2 _ _ ix ⟨t,tf,o⟩),o⟩
  · exact fun i p => mf.1.2 _ ((sx i).2 p)

theorem fromFn {P Q : M → Prop} (mf : IU842.fn f P Q)
    (sx : ∀ i, i ∈ᵐ X ↔ P i) (sy : ∀ j, j ∈ᵐ Y ↔ Q j) : Maps f X Y := by
  refine ⟨⟨?_,fun i h => mf.2 i ((sx i).1 h)⟩,?_⟩
  · intro t tf
    obtain ⟨i,j,ix,_,o⟩ := mf.1 t tf
    exact ⟨i,j,(sx i).2 ix,o⟩
  · exact fun i j _ a => (sy j).2 (IU842.fn.typed mf a).2

theorem seq_maps : IU842.seq w n x ↔ Maps x n w :=
  ⟨fun h => fromFn h (fun _ => Iff.rfl) (fun _ => Iff.rfl),
    fun h => h.fn (fun _ => Iff.rfl) (fun _ => Iff.rfl)⟩
end IU844
