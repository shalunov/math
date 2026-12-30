import IU13BMountDeriveBoolean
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

namespace Derived
variable {I' J' D' C' B' d m a' b' n' δ γ : M.obj}

def LayerBook (M : ZFCModel.{0}) (j ρ D A K : M.obj) :=
  M.Rel D (M.power (M.power A)) K (fun p B =>
    ∃ n S C, p = M.ordered n S ∧ M.atPair j S C ∧
      ∀ t, M.mem t B ↔ M.Map t n ρ ∧ M.mem t C)

theorem book (M : ZFCModel.{0}) (j ρ D A : M.obj) : ∃ K, LayerBook M j ρ D A K :=
  M.relate D (M.power (M.power A)) (push j (M.env ρ))
    (fun s => ∃ n S C, s 0 = M.ordered n S ∧ M.atPair (s 2) S C ∧
      ∀ t, M.mem t (s 1) ↔ M.Map t n (s 3) ∧ M.mem t C) (by sets16410)

theorem LayerBook.pick (k : LayerBook M j ρ D A K) (e : Elementary M X Y j)
    (keys : M.Product M.omega (M.power (M.power I)) D) (stock : M.Product M.omega ρ A)
    (nw : M.mem n M.omega) (sx : M.mem S X) (si : M.sub S (M.power I)) :
    ∃ B, M.atPair K (M.ordered n S) B ∧ ∀ t, M.mem t B ↔ M.Map t n ρ ∧ M.mem t (M.app j S) := by
  obtain ⟨B,b⟩ := M.cut (M.power A) (push n (push ρ (M.env (M.app j S))))
    (fun s => M.Map (s 0) (s 1) (s 2) ∧ M.mem (s 0) (s 3)) (by sets16410)
  change ∀ t, M.mem t B ↔ M.mem t (M.power A) ∧ M.Map t n ρ ∧ M.mem t (M.app j S) at b
  have v t := (b t).trans (and_iff_right_of_imp (fun a => Calculus.row_bound stock nw a.1))
  exact ⟨B,(k.2 _ _ ((keys _).mpr ⟨_,_,nw,(M.laws.power_spec _ _).mpr si,rfl⟩)
    ((M.laws.power_spec _ _).mpr (fun _ a => ((b _).mp a).1))).mpr
    ⟨_,_,_,rfl,(e.1.2 _ sx).2,v⟩,v⟩

theorem LayerBook.read (k : LayerBook M j ρ D A K) (e : Elementary M X Y j)
    (keys : M.Product M.omega (M.power (M.power I)) D)
    (z : M.atPair K (M.ordered n S) B) :
    M.mem S (M.power (M.power I)) ∧ ∀ t, M.mem t B ↔ M.Map t n ρ ∧ M.mem t (M.app j S) := by
  obtain ⟨_,_,a,b,h⟩ := k.1 _ z
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) h
  obtain ⟨_,_,_,v,g,p⟩ := (k.2 _ _ a b).mp z
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) v
  obtain ⟨_,_,_,m,u⟩ := (keys _).mp a
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) u
  rw [← map_at e.1 g] at p
  exact ⟨m,p⟩

end Derived
end IU13B1.Neeman
