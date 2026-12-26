module

public import IU157Obstruction
public import IU157Companion

/-! The negative clause of §15.7.2 on the finite tests of §15.7.1. -/

@[expose] public section
open FirstOrder FirstOrder.Language

universe u

namespace IU.Root.Ch17.JointGroups.Boundary.Olive

variable {L : Language.{u,u}} {T S : L.Theory}

/-- The original structures underlying the bundled nonempty models. -/
def classOf (T : L.Theory) : Class L :=
  fun M s => @Language.Theory.Model L M s T ∧ Nonempty M

private theorem map_qf_block {M N : Type u} [L.Structure M] [L.Structure N]
    (e : M ↪[L] N) {r n : ℕ} {φ : L.Formula (Fin r × Fin n)} (hq : φ.IsQF)
    (x : Fin r → Fin n → M) (y : Fin r → Fin n → N)
    (hy : ∀ i, y i = e ∘ x i) (hx : φ.Realize (fun i => x i.1 i.2)) :
    φ.Realize (fun i => y i.1 i.2) := by
  have h := (hq.realize_embedding e (v := fun i => x i.1 i.2) (xs := default)).mpr hx
  rw [Subsingleton.elim (e ∘ (default : Fin 0 → M)) default] at h
  simpa only [Formula.Realize, hy, Function.comp_def] using h

/-- Extend each finite witness and keep all formulas and tuple coordinates. -/
theorem companion_finite {n : ℕ} {p : Tests L n} (h : SemanticModelCompanion T S)
    (hq : p.QF) (hd : p.FiniteDiagrams (classOf T)) : p.FiniteDiagrams (classOf S) := by
  intro k f
  obtain ⟨M,s,⟨hM,hne⟩,a,ha⟩ := hd k f
  let _ : L.Structure M := s
  obtain ⟨N,⟨e⟩⟩ := h.extend hM.bundled
  let push (x : Fin n → M) : Fin n → N := fun i => e (x i)
  refine ⟨N,N.struc,⟨N.is_model,N.nonempty'⟩,push ∘ a,
    intervalRealizes_map push ?_ ?_ ha⟩
  · intro b x y hxy
    exact map_qf_block e (hq.1 b) ![x,y] ![push x,push y]
      (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) hxy
  · intro x y z hxyz
    exact map_qf_block e hq.2 ![x,y,z] ![push x,push y,push z]
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))) hxyz

/-- The identical quantifier-free tests exclude H in every companion
model because the original theory is universal. -/
theorem companion_strong [T.IsUniversal] (h : SemanticModelCompanion T S) :
    StrongQF (classOf T) → StrongQF (classOf S) := by
  rintro ⟨n,p,q,d,hH⟩
  refine ⟨n,p,q,companion_finite h q d,?_⟩
  intro M s hM
  obtain ⟨hS,hne⟩ := hM
  exact hH M ⟨h.models hS.bundled,hne⟩

#print axioms companion_finite
#print axioms companion_strong

end IU.Root.Ch17.JointGroups.Boundary.Olive
