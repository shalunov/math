import IU13BMountEdgeGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

/-- Code an actual anticollapse via an enumeration of its range. No
enumeration of the collapsed transitive set is needed in the issuer. -/
theorem RangeOf.pullback {f : M.obj} (r : RangeOf M j B H) (e : Elementary M B A j)
    (m : M.Map f V H) (o : M.Onto f V H)
    (p : M.Rel V V μ (fun i k => M.mem (M.app f i) (M.app f k))) :
    ∃ G, M.Map G V B ∧ M.Onto G V B ∧
      M.Rel V V μ (fun i k => M.mem (M.app G i) (M.app G k)) := by
  obtain ⟨D,d⟩ := M.relate V B (push j (M.env f))
    (fun s => ∃ y, M.atPair (s 2) (s 1) y ∧ M.atPair (s 3) (s 0) y) (by sets16410)
  change M.Rel V B D (fun i x => ∃ y, M.atPair j x y ∧ M.atPair f i y) at d
  obtain ⟨G,g,l⟩ := select d (by
    intro i a
    obtain ⟨x,u,c⟩ := (r _).mp (m.2 _ a).1
    exact ⟨x,u,_,(e.1.2 _ u).2,c.symm ▸ (m.2 _ a).2⟩)
  have eq i (v : M.mem i V) : M.app f i = M.app j (M.app G i) := by
    obtain ⟨_,u,t⟩ := l i v
    exact (map_at m t).trans (map_at e.1 u).symm
  refine ⟨G,g,?_,p.1,?_⟩
  · intro x xb
    obtain ⟨i,iv,fj⟩ := o _ ((r _).mpr ⟨x,xb,rfl⟩)
    exact ⟨i,iv,e.2.1 _ _ (g.2 _ iv).1 xb ((eq _ iv).symm.trans fj)⟩
  intro i k u v
  have t : M.atPair μ i k ↔ M.mem (M.app f i) (M.app f k) := p.2 _ _ u v
  rw [eq _ u,eq _ v] at t
  exact t.trans (e.mem_iff (g.2 _ u).1 (g.2 _ v).1)
end IU13B1.Neeman
