import IU13BMountBankShift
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

open Los
def Off (M : ZFCModel.{0}) (X C i k t : M.obj) :=
  ∀ j, M.mem j X → j ≠ i → ∀ f, M.mem f X → ∀ x, M.mem x X →
    graphIn M X C j f → graphIn M X t j x → graphIn M X f k x

def Aligned (M : ZFCModel.{0}) (X t i f k : M.obj) :=
  ∃ y, M.mem y X ∧ graphIn M X t i y ∧ graphIn M X f k y

theorem off_adm (M : ZFCModel.{0}) :
    Adm M (fun Z v => Off M Z (v 0) (v 2) (v 4) (v 5)) := by
  have a := graphIn_adm_wide M 12 0 6 7 (by decide) (by decide) (by decide)
  have b := graphIn_adm_wide M 12 5 6 8 (by decide) (by decide) (by decide)
  have c := graphIn_adm_wide M 12 7 4 8 (by decide) (by decide) (by decide)
  exact (((equal M 6 2).neg).imp (((a.imp (b.imp c)).all 8).all 7)).all 6

theorem align_adm (M : ZFCModel.{0}) :
    Adm M (fun Z v => Aligned M Z (v 5) (v 2) (v 3) (v 4)) := by
  have a := graphIn_adm_wide M 12 5 2 6 (by decide) (by decide) (by decide)
  have b := graphIn_adm_wide M 12 3 4 6 (by decide) (by decide) (by decide)
  exact (a.and b).some 6

theorem off_iff (p : M.isTrans X) (cx : M.mem C X) (kx : M.mem k X) (tx : M.mem t X) :
    Off M X C i k t ↔
      ∀ j f x, j ≠ i → M.atPair C j f → M.atPair t j x → M.atPair f k x := by
  constructor
  · intro g j f x ne a b
    have jx := arg_left p cx a
    have fx := edge_mem p cx a
    have xx := edge_mem p tx b
    exact (graphIn_iff p fx kx xx).mp
      (g _ jx ne _ fx _ xx ((graphIn_iff p cx jx fx).mpr a) ((graphIn_iff p tx jx xx).mpr b))
  intro g j jx ne f fx x xx a b
  exact (graphIn_iff p fx kx xx).mpr
    (g _ _ _ ne ((graphIn_iff p cx jx fx).mp a) ((graphIn_iff p tx jx xx).mp b))

theorem off_column (p : Local M X) (c : Columns M X κ n C) (nw : M.mem n M.omega)
    (kx : M.mem k X) (ik : M.mem k κ) (ms : M.Map s n X) (r : RowAt M C k s) (mt : M.Map t n X) :
    Off M X C i k t ↔ column M n X s t i := by
  rw [off_iff p.trans (p.rows _ nw _ c.family) kx (p.rows _ nw _ mt)]
  constructor
  · intro h
    refine ⟨ms,mt,fun j jn ne => ?_⟩
    rw [(row c ik ms).mp r _ jn]
    exact map_at (c.functions _ jn) (h _ _ _ ne (c.family.2 _ jn).2 (mt.2 _ jn).2)
  intro h j f x ne a b
  have jn := (pair_domain mt b).1
  rw [←map_at mt b,←h.2.2 _ jn ne]
  exact r _ _ _ a (ms.2 _ jn).2

end Bank
end IU13B1.Neeman
