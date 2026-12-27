import IU823Real
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}

namespace Machine
variable {o t : Fn M} {F W : M.obj} {n : N M}
def entry (M : Model.{u}) (F : M.obj) (j : N M) := val M (read M F j.v)

/-- Numeric opcodes. The two operands of pair/composition/recursion
and the three operands of conditional are themselves packed using cp.
All register references point strictly back. -/
def Row (o : Fn M) (F : M.obj) (n r : N M) (t : Fn M) :=
  (r = cp 0 0 ∧ t = o) ∨
  (r = cp 1 0 ∧ t = fun i => i) ∨
  (∃ a, r = cp (S 1) a ∧ t = fun _ => a) ∨
  (∃ j, j < n ∧
    ((r = cp (S (S 1)) j ∧ t = (fun i => S (entry M F j i))) ∨
     (r = cp (S (S (S 1))) j ∧ t = (fun i => lo (entry M F j i))) ∨
     (r = cp (S (S (S (S 1)))) j ∧ t = (fun i => hi (entry M F j i))) ∨
     (r = cp (S (S (S (S (S 1))))) j ∧
       (∀ i, entry M F j (cp i (t i)) = 0 ∧ ∀ k, k < t i → entry M F j (cp i k) ≠ 0)))) ∨
  (∃ j k, j < n ∧ k < n ∧
    ((r = cp (S (S (S (S (S (S 1)))))) (cp j k) ∧
       t = (fun i => entry M F j (entry M F k i))) ∨
     (r = cp (S (S (S (S (S (S (S 1))))))) (cp j k) ∧
       t = (fun i => cp (entry M F j i) (entry M F k i))) ∨
     (r = cp (S (S (S (S (S (S (S (S 1)))))))) (cp j k) ∧
       t = (fun i => iter (entry M F j (lo i))
           (fun a b => entry M F k (cp (lo i) (cp a b))) (hi i))))) ∨
  (∃ j k l, j < n ∧ k < n ∧ l < n ∧
     r = cp (S (S (S (S (S (S (S (S (S 1))))))))) (cp j (cp k l)) ∧
     t = (fun i => if entry M F j i = 0 then entry M F k i else entry M F l i))

set_option maxHeartbeats 4000000 in
theorem rowD (ho : Inside o) (F : M.obj) (u : Num A i) (v : Num A j) :
    D A (fun a => Row o F (i a) (j a) (entry M F (i a))) := by
  obtain ⟨g,rfl⟩ := ho.repr
  unfold Row entry
  fx

theorem rowExists (e : Past M F n W) (h : Instruction o W t) :
    ∃ r, Row o F n r t := by
  have get {f} (d : Table W f) : ∃ j, j < n ∧ f = entry M F j := by
    obtain ⟨z,hz,g⟩ := d
    obtain ⟨j,hj,rfl⟩ := (e z).mp hz
    exact ⟨_,hj,g.fun_eq.symm⟩
  rcases h with h|h|⟨a,rfl⟩|⟨f,hf,r⟩|⟨f,g,hf,hg,r⟩|⟨f,g,l,hf,hg,hl,r⟩
  · exact ⟨_,.inl ⟨rfl,h⟩⟩
  · exact ⟨_,.inr (.inl ⟨rfl,h⟩)⟩
  · exact ⟨_,.inr (.inr (.inl ⟨a,rfl,rfl⟩))⟩
  · obtain ⟨j,hj,rfl⟩ := get hf
    rcases r with r|r|r|r
    · exact ⟨_,.inr (.inr (.inr (.inl ⟨j,hj,.inl ⟨rfl,r⟩⟩)))⟩
    · exact ⟨_,.inr (.inr (.inr (.inl ⟨j,hj,.inr (.inl ⟨rfl,r⟩)⟩)))⟩
    · exact ⟨_,.inr (.inr (.inr (.inl ⟨j,hj,.inr (.inr (.inl ⟨rfl,r⟩))⟩)))⟩
    · exact ⟨_,.inr (.inr (.inr (.inl ⟨j,hj,.inr (.inr (.inr ⟨rfl,r⟩))⟩)))⟩
  · obtain ⟨j,hj,rfl⟩ := get hf
    obtain ⟨k,hk,rfl⟩ := get hg
    rcases r with r|r|r
    · exact ⟨_,.inr (.inr (.inr (.inr (.inl ⟨j,k,hj,hk,.inl ⟨rfl,r⟩⟩))))⟩
    · exact ⟨_,.inr (.inr (.inr (.inr (.inl ⟨j,k,hj,hk,.inr (.inl ⟨rfl,r⟩)⟩))))⟩
    · exact ⟨_,.inr (.inr (.inr (.inr (.inl ⟨j,k,hj,hk,.inr (.inr ⟨rfl,r⟩)⟩))))⟩
  · obtain ⟨j,hj,rfl⟩ := get hf
    obtain ⟨k,hk,rfl⟩ := get hg
    obtain ⟨m,hm,rfl⟩ := get hl
    exact ⟨_,.inr (.inr (.inr (.inr (.inr ⟨j,k,m,hj,hk,hm,rfl,r⟩))))⟩

theorem rowSound {r} (e : Past M F n W)
    (g : ∀ j, j < n → Graph (entry M F j) (read M F j.v))
    (h : Row o F n r t) : Instruction o W t := by
  have get (j) (hj : j < n) : Table W (entry M F j) :=
    ⟨_,(e _).mpr ⟨_,hj,rfl⟩,g j hj⟩
  rcases h with ⟨_,h⟩|⟨_,h⟩|⟨a,_,h⟩|⟨j,hj,u⟩|⟨j,k,hj,hk,u⟩|⟨j,k,l,hj,hk,hl,_,u⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨a,h⟩))
  · refine .inr (.inr (.inr (.inl ⟨_,get j hj,?_⟩)))
    rcases u with h|h|h|h
    · exact .inl h.2
    · exact .inr (.inl h.2)
    · exact .inr (.inr (.inl h.2))
    · exact .inr (.inr (.inr h.2))
  · refine .inr (.inr (.inr (.inr (.inl ⟨_,_,get j hj,get k hk,?_⟩))))
    rcases u with h|h|h
    · exact .inl h.2
    · exact .inr (.inl h.2)
    · exact .inr (.inr h.2)
  · exact .inr (.inr (.inr (.inr (.inr ⟨_,_,_,get j hj,get k hk,get l hl,u⟩))))
end Machine
end IU823FO
