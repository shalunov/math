import IU13BMountBankCarry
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

def Diagonal (M : ZFCModel.{0}) (Z C k t : M.obj) :=
  ∀ j, M.mem j Z → ∀ f, M.mem f Z → ∀ x, M.mem x Z →
    graphIn M Z C j f → graphIn M Z t j x → graphIn M Z f k x

theorem diagonal_adm (M : ZFCModel.{0}) :
    Adm M (fun Z v => Diagonal M Z (v 0) (v 3) (v 4)) := by
  have a := graphIn_adm_wide M 12 0 5 6 (by decide) (by decide) (by decide)
  have b := graphIn_adm_wide M 12 4 5 7 (by decide) (by decide) (by decide)
  have c := graphIn_adm_wide M 12 6 3 7 (by decide) (by decide) (by decide)
  exact (((a.imp (b.imp c)).all 7).all 6).all 5

theorem diagonal (p : M.isTrans Z) (cz : M.mem C Z) (kz : M.mem k Z) (tz : M.mem t Z) :
    Diagonal M Z C k t ↔ Los.RowAt M C k t := by
  constructor
  · intro g j f x a b
    have jz := arg_left p cz a
    have fz := edge_mem p cz a
    have xz := edge_mem p tz b
    exact (graphIn_iff p fz kz xz).mp
      (g _ jz _ fz _ xz ((graphIn_iff p cz jz fz).mpr a) ((graphIn_iff p tz jz xz).mpr b))
  intro g j jz f fz x xz a b
  exact (graphIn_iff p fz kz xz).mpr
    (g _ _ _ ((graphIn_iff p cz jz fz).mp a) ((graphIn_iff p tz jz xz).mp b))

def Across (M : ZFCModel.{0}) (A D : M.obj) : Pred M :=
  fun Z v => ∀ k, M.mem k Z → M.mem k (v 1) →
    ∀ t, M.mem t Z → M.mem t A → Diagonal M Z (v 0) k t → (M.mem k (v 2) ↔ M.mem t D)

theorem Ready.across (z : Ready M m) (b : Book M X Y m U V K)
    (rows : Space M m (fun Z v => Diagonal M Z (v 0) (v 3) (v 4)))
    (nw : M.mem n M.omega) (l₀ : codes M n X A) (r₀ : codes M n Y B)
    (gen : ∀ H, Closed M n X Y A B H → M.atPair H D E) :
    Wrote b (Across M A D) (Across M B E) := by
  have u := Wrote.toSlot (i := 0) (j := 4) (p := fun x => M.mem x A) (q := fun x => M.mem x B)
    (z.domain b nw l₀ r₀) (by decide) (by decide) (by decide)
  have v := Wrote.toSlot (i := 0) (j := 4) (p := fun x => M.mem x D) (q := fun x => M.mem x E)
    (z.translate b nw l₀ r₀ gen) (by decide) (by decide) (by decide)
  have g := (b.memAt 3 2 (by decide) (by decide)).iff v
  have a := (u.imp ((rows b).imp g)).all 4 (by decide)
  exact ((b.memAt 3 1 (by decide) (by decide)).imp a).all 3 (by decide)

end Bank
end IU13B1.Neeman
