import IU13BMountDeriveTable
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

set_option maxHeartbeats 40000000

theorem select_shape (p : Shape) (S U : M.obj) (prod : M.Product κ κ I)
    (cube : M.Product I κ D) :
    ∃ A, M.sub A D ∧ ∀ x, Within M κ x → (Hit M A x ↔ p.test M S U x) := by
  have box x (h : Within M κ x) :
      M.mem (M.ordered (M.ordered (x 0) (x 1)) (x 2)) D :=
    (cube _).mpr ⟨_,_,(prod _).mpr ⟨_,_,h 0,h 1,rfl⟩,h 2,rfl⟩
  match p with
  | .negative =>
    obtain ⟨A,a⟩ := M.cut D (M.env S) (fun v => ¬ M.mem (v 0) (v 1)) (by sets16410)
    exact ⟨A,fun z h => ((a z).mp h).1,fun x h => (a _).trans (and_iff_right (box x h))⟩
  | .joint =>
    obtain ⟨A,a⟩ := M.cut D (push S (M.env U))
      (fun v => M.mem (v 0) (v 1) ∧ M.mem (v 0) (v 2)) (by sets16410)
    exact ⟨A,fun z h => ((a z).mp h).1,fun x h => (a _).trans (and_iff_right (box x h))⟩
  | .unary i =>
    let p := Shape.unary i
    obtain ⟨A,a⟩ := M.cut D (push S (M.env U))
      (fun s => ∃ i j k w, w = M.ordered i j ∧ s 0 = M.ordered w k ∧
        p.test M (s 1) (s 2) (Neeman.triple M i j k)) (by
        unfold p
        fin_cases i <;> sets16410)
    change ∀ z, M.mem z A ↔ M.mem z D ∧ ∃ i j k w, w = M.ordered i j ∧ z = M.ordered w k ∧
        p.test M S U (Neeman.triple M i j k) at a
    refine ⟨A,fun z h => ((a z).mp h).1,?_⟩
    intro x h
    have same : Neeman.triple M (x 0) (x 1) (x 2) = x := by
      funext k
      fin_cases k <;> rfl
    unfold Hit
    rw [a]
    constructor
    · rintro ⟨_,i,j,k,_,rfl,e,t⟩
      obtain ⟨ef,rfl⟩ := ordered_inj (M := M) e
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ef
      exact same ▸ t
    exact fun t => ⟨(cube _).mpr ⟨_,_,(prod _).mpr ⟨_,_,h 0,h 1,rfl⟩,h 2,rfl⟩,
      _,_,_,_,rfl,rfl,same.symm ▸ t⟩
  
  | .binary i j =>
    let p := Shape.binary i j
    obtain ⟨A,a⟩ := M.cut D (push S (M.env U))
      (fun s => ∃ i j k w, w = M.ordered i j ∧ s 0 = M.ordered w k ∧
        p.test M (s 1) (s 2) (Neeman.triple M i j k)) (by
        unfold p
        fin_cases i <;> fin_cases j <;> sets16410)
    change ∀ z, M.mem z A ↔ M.mem z D ∧ ∃ i j k w, w = M.ordered i j ∧ z = M.ordered w k ∧
        p.test M S U (Neeman.triple M i j k) at a
    refine ⟨A,fun z h => ((a z).mp h).1,?_⟩
    intro x h
    have same : Neeman.triple M (x 0) (x 1) (x 2) = x := by
      funext k
      fin_cases k <;> rfl
    unfold Hit
    rw [a]
    constructor
    · rintro ⟨_,i,j,k,_,rfl,e,t⟩
      obtain ⟨ef,rfl⟩ := ordered_inj (M := M) e
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ef
      exact same ▸ t
    exact fun t => ⟨(cube _).mpr ⟨_,_,(prod _).mpr ⟨_,_,h 0,h 1,rfl⟩,h 2,rfl⟩,
      _,_,_,_,rfl,rfl,same.symm ▸ t⟩
  
end Derived
end IU13B1.Neeman
