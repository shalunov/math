import IU13BMountBankVary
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
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}


namespace Bank
open Calculus
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}
variable {m : Nat} {p₁ p₂ q₁ q₂ : Pred M}
variable {b₀ : Book M X Y m U V K}

theorem Ready.translate (z : Ready M m) (b : Book M X Y m U V K)
    (nw : M.mem n M.omega) (l₀ : codes M n X A) (r₀ : codes M n Y B)
    (gen : ∀ H, Closed M n X Y A B H → M.atPair H D E) :
    Wrote b (Read M D) (Read M E) := by
  obtain ⟨H,h⟩ := M.relate (M.power A) (M.power B)
    (push U (push V (push K (M.env (num M 0)))))
    (fun v => Packed M (v 2) (v 3) (v 4) (v 5) (v 0) (v 1))
    (by unfold Packed Records; sets16410)
  change M.Rel (M.power A) (M.power B) H (Packed M U V K (num M 0)) at h
  have entry d e : M.atPair H d e ↔ M.sub d A ∧ M.sub e B ∧ Wrote b (Read M d) (Read M e) := by
    constructor
    · intro g
      obtain ⟨_,_,da,eb,t⟩ := h.1 _ g
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) t
      exact ⟨(M.laws.power_spec _ _).mp da,(M.laws.power_spec _ _).mp eb,
        b.packed_iff.mp ((h.2 _ _ da eb).mp g)⟩
    exact fun ⟨d,e,w⟩ => (h.2 _ _ ((M.laws.power_spec _ _).mpr d)
      ((M.laws.power_spec _ _).mpr e)).mpr (b.packed_iff.mpr w)
  suffices h₀ : Closed M n X Y A B H from ((entry _ _).mp (gen _ h₀)).2.2
  constructor
  · intro i j u v d e q
    apply (entry _ _).mpr
    rcases q with ⟨x,y⟩|⟨x,y⟩ <;>
      exact ⟨fun _ m => ((x _).mp m).1,fun _ m => ((y _).mp m).1,z.atom_case b nw l₀ r₀ u v x y⟩
  · intro d e de x y a c
    have p := ((entry _ _).mp de).2.2
    exact (entry _ _).mpr ⟨fun _ m => ((a _).mp m).1,fun _ m => ((c _).mp m).1,
      ((z.domain b nw l₀ r₀).and p.neg).congr (fun _ _ => (a _).symm) (fun _ _ => (c _).symm)⟩
  · intro d e x y de xy f g a c
    obtain ⟨u,v,p⟩ := (entry _ _).mp de
    have q := ((entry _ _).mp xy).2.2
    exact (entry _ _).mpr ⟨fun _ m => u _ ((a _).mp m).1,fun _ m => v _ ((c _).mp m).1,
      (p.and q).congr (fun _ _ => (a _).symm) (fun _ _ => (c _).symm)⟩
  intro i hi d e de x y a c
  obtain ⟨u,v,p⟩ := (entry _ _).mp de
  exact (entry _ _).mpr ⟨fun _ m => (l₀ _).mpr ((a _).mp m).choose_spec.2.1,
    fun _ m => (r₀ _).mpr ((c _).mp m).choose_spec.2.1,z.vary_case b nw l₀ r₀ hi p u v a c⟩

end Bank
end IU13B1.Neeman
