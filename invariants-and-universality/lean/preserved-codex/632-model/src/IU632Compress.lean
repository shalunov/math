import IU632Bound

/-! Encode a table by its binary graph. Below any internal cutoff,
the set of addresses occupied by either table is bounded. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open Classical
def binaryTable (p : Fn M) : Real M := tape (fun j => if ∃ i, j = cp i (p i) then 1 else 0)

theorem rv_binaryTable {Γ : Type u} {A : Ctx M Γ} {p : Γ → Fn M} (h : FnV A p) :
    RV A (fun a => binaryTable (p a)) := by
  obtain ⟨_,_,rfl⟩ := h.repr
  apply FnV.tape
  unfold FnV
  fd

theorem mem_binaryTable {p : Fn M} (hp : Inside p) (j : N M) :
    M.mem j.v (binaryTable p).v ↔ ∃ i, j = cp i (p i) := by
  have h : Inside (fun j => if ∃ i, j = cp i (p i) then 1 else 0) := by
    rw [← hp.graph.fun_eq]
    apply graph_exists
    fd
  rw [binaryTable,h.spec.2]
  by_cases e : ∃ i, j = cp i (p i) <;> simp [e,nz]

theorem table_bound {p : Fn M} (hp : Inside p) (n : N M) :
    ∃ b, ∀ i, i < n → cp i (p i) < b := by
  apply D.ind (r:=fun t => ∃ b, ∀ i, i < t → cp i (p i) < b) _ _ _ n
  · rw [← hp.graph.fun_eq]; fd
  · exact ⟨0,fun i hi => (lt0 _ hi).elim⟩
  rintro k ⟨b,h⟩
  refine ⟨plus b (S (cp k (p k))),fun i hi => ?_⟩
  rcases ltS.mp hi with rfl|lt
  · exact tll (next _) (leQ _ _)
  · exact tll (h i lt) (leP _ _)

theorem binaryTable_iff {p q : Fn M} (hp : Inside p) (hq : Inside q) :
    E0 (binaryTable p) (binaryTable q) ↔ ∃ n, ∀ i, n ≤ i → p i = q i := by
  simp only [E0,bits_iff,mem_binaryTable hp,mem_binaryTable hq]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,fun i hi => ?_⟩
    obtain ⟨k,hk⟩ := (h (cp i (p i)) (ll hi (cpL _ _))).mp ⟨i,rfl⟩
    obtain ⟨rfl,e⟩ := cp_inj hk
    exact e
  · rintro ⟨n,h⟩
    obtain ⟨a,u⟩ := table_bound hp n
    obtain ⟨b,v⟩ := table_bound hq n
    refine ⟨plus a b,?_⟩
    intro j hj
    constructor
    · rintro ⟨i,rfl⟩
      have hi := (total n i).resolve_right fun e => nlt (ll (leP _ _) hj) (u i e)
      exact ⟨i,congrArg (cp i) (h i hi)⟩
    · rintro ⟨i,rfl⟩
      have hi := (total n i).resolve_right fun e => nlt (ll (leQ _ _) hj) (v i e)
      exact ⟨i,congrArg (cp i) (h i hi).symm⟩

end InvariantsUniversality.Chapter6.InternalJ
