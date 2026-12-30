import IU13BMountBankSuccessor
import RelayShortDerivedMarkerNative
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

structure Table (M : ZFCModel.{0}) (X j D A E : M.obj) : Prop where
  bound : M.mem (M.power D) X
  map : M.Map E (M.power D) (M.power A)
  read : ∀ S i, M.sub S D → (M.mem i (M.app E S) ↔ M.mem i A ∧ M.mem i (M.app j S))

theorem table (e : Elementary M X Y j) (tx : M.isTrans X) (d : M.mem (M.power D) X)
    (A : M.obj) : ∃ E, Table M X j D A E := by
  obtain ⟨E,g,r⟩ := actual_derived_extender_table (Λ := A) e tx d
  exact ⟨E,d,g,r⟩

theorem Table.edge (t : Table M X j D A E) (s : M.atPair E S C) (tx : M.isTrans X) :
    M.mem S X ∧ ∀ i, M.mem i A → (M.mem i C ↔ M.mem i (M.app j S)) := by
  have u := (pair_domain t.map s).1
  rw [← map_at t.map s]
  exact ⟨tx _ t.bound _ u, fun i h => (t.read _ _ ((M.laws.power_spec _ _).mp u)).trans (and_iff_right h)⟩

theorem Table.pair (t : Table M X j D I E) (p : M.Product ρ ρ I)
    (s : M.atPair E S C) (tx : M.isTrans X) {a b : M.obj} (u : M.mem a ρ) (v : M.mem b ρ) :
    M.atPair C a b ↔ M.atPair (M.app j S) a b :=
  (t.edge s tx).2 _ ((p _).mpr ⟨a,b,u,v,rfl⟩)

theorem Table.row (t : Table M X j D J E) (p : M.Product ρ ρ I) (q : M.Product I ρ J)
    (s : M.atPair E S C) (tx : M.isTrans X) {a : Row M} (u : Within M ρ a) :
    Hit M C a ↔ Hit M (M.app j S) a :=
  (t.edge s tx).2 _ ((q _).mpr ⟨_,_,(p _).mpr ⟨_,_,u 0,u 1,rfl⟩,u 2,rfl⟩)

theorem Table.local_power (t : Table M X j D A E) {N : M.obj}
    (q : M.isTrans N) (h : M.mem (M.power D) N) (l : M.mem (M.power A) N) :
    PowerMap M N D A E := by
  have pw B (b : M.mem (M.power B) N) : PowAt M N B (M.power B) :=
    fun i => ⟨fun z => ⟨q _ b _ z,(M.laws.power_spec _ _).mp z⟩,fun z =>
      (M.laws.power_spec _ _).mpr z.2⟩
  exact ⟨_,_,pw _ h,pw _ l,t.map⟩

end Derived
end IU13B1.Neeman
