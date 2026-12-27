import IU863Labels
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4200
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}

namespace Labels

theorem cone_or {P : M.obj → Prop} (ad : AD M) (d : D (base M) P) :
    Cone (fun x => P (degree x)) ∨ Cone (fun x => ¬ P (degree x)) := by
  obtain ⟨D,_,e,_⟩ := quotient M
  obtain ⟨Y,y⟩ := sep D d
  obtain ⟨R,t⟩ := replace Y ((V.const M.empty).ord (V.root M))
  have v (x : Real M) : test M R M.empty x ↔ P (degree x) := by
    constructor
    · intro h
      obtain ⟨a,ha,he⟩ := (t _).mp h
      rw [(op_inj (M:=M) he).2]
      exact ((y _).mp ha).2
    · intro h
      exact (t _).mpr ⟨_,(y _).mpr ⟨(e _).mpr ⟨x,rfl⟩,h⟩,rfl⟩
  obtain ⟨s,u⟩ := decided ad R M.empty
  by_cases a : WinAt M R M.empty s True
  · exact .inl ⟨code s,fun x hx => (v x).mp ((decision_value u x hx).mpr a)⟩
  · exact .inr ⟨code s,fun x hx b => a ((decision_value u x hx).mp ((v x).mpr b))⟩

theorem constant_index {P : N M → Real M → Prop} (ad : AD M) (d : ChoiceDef M P)
    (u : ∀ i, Cone (P i) ∨ Cone (fun a => ¬ P i a))
    (h : Cone (fun a => ∃ i, P i a)) : ∃ i, Cone (P i) := by
  apply Classical.byContradiction
  intro no
  let Q : N M → Real M → Prop := fun i a => ∀ r, TLe a r → ¬ P i r
  have g : ChoiceDef M Q := by
    intro Γ A i x t v
    apply D.allR
    let r := RV.view (V.last A)
    exact (D.TLe v.up r).imp (d t.up r).neg
  obtain ⟨G,b⟩ := real_choice ad g (fun i => (u i).resolve_left (fun z => no ⟨_,z⟩))
  obtain ⟨r,hr⟩ := pack_entry M G
  obtain ⟨a,ha⟩ := h
  obtain ⟨i,v⟩ := ha (join a r) (join_l _ _)
  have le := (col_le r i).trans (join_r a r)
  rw [hr] at le
  exact b i _ le v

variable {f g : Real M → M.obj}

theorem graph_read (h : DMap g) : ∃ G : M.obj, ∀ r, read M G (degree r) = g r := by
  obtain ⟨G,t,k⟩ := (dmap_iff _).mp h
  refine ⟨G,fun r => ?_⟩
  have a : M.atPair G (degree r) (g r) := (t _).mpr ⟨r,rfl⟩
  exact pick_spec a (fun _ p => k _ _ _ p a)

theorem uniform_arity (ad : AD M) (hf : DMap f) (ht : DegreeValued f) (hp : Push f)
    (hg : DMap g) (fin : ∀ r, FiniteSet (M:=M) (g r))
    (deg : ∀ r z, M.mem z (g r) → ∃ x : Real M, z = degree x)
    (pos : AE (fun r => g r ≠ M.empty)) :
    ∃ n : N M, 0 < n ∧ AE (fun r => ∃ s, Enumerate (g r) n s) := by
  obtain ⟨F,v⟩ := graph_read hf
  obtain ⟨G,w⟩ := graph_read hg
  let P := fun n x => Arity M (read M G (f x)) n
  have d : ChoiceDef M P := by
    intro Γ A i x a b
    exact arityD ((V.const G).rd (Field.graph hf.1 b)) a
  have u (i) : Cone (P i) ∨ Cone (fun a => ¬ P i a) := by
    have z := cone_or (P:=fun t => Arity M (read M G (read M F t)) i) ad
      (arityD ((V.const G).rd ((V.const F).rd (V.root M))) (Num.const _))
    simp only [v] at z
    exact z
  have p : AE (fun r : Real M => read M G (degree r) ≠ M.empty) := by
    simp only [w]; exact pos
  have q := (push_test ht hp (P:=fun t => read M G t ≠ M.empty) (by fo)).mpr p
  have t : Cone (fun x => ∃ i, P i x) := by
    apply q.mono
    intro x hx
    obtain ⟨r,e⟩ := ht x
    unfold P
    rw [e,w] at hx ⊢
    exact arity_exists ad hx (fin r) (deg r)
  obtain ⟨n,b⟩ := constant_index ad d u t
  have a := (push_test ht hp (P:=fun t => Arity M (read M G t) n)
    (arityD ((V.const G).rd (V.root M)) (Num.const _))).mp b
  simp only [w] at a
  obtain ⟨_,j,_⟩ := b.some
  exact ⟨n,j,a.mono (fun _ v => v.2)⟩

end Labels

end IU863
end
