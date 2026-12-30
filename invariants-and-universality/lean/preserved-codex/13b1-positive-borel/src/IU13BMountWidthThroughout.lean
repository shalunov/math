import IU13BMountBankDown
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
open RankSets
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c δ W' : M.obj}
set_option maxHeartbeats 20000000
namespace Bank
open Calculus
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}
variable {m : Nat} {p₁ p₂ q₁ q₂ : Pred M}
variable {b₀ : Book M X Y m U V K}

def Throughout (M : ZFCModel.{0}) (D : M.obj) : Pred M :=
  fun Z v => ∀ κ, M.mem κ Z → M.mem κ (v 0) → ∀ C, M.mem C Z →
    Demand M D Z (push C (push κ (M.env (v 2))))

theorem throughout_transfer (p : Local M X) (q : Local M Y) (e : Elementary M X Y j)
    (nw : M.mem n M.omega) (l₀ : codes M n X A) (r₀ : codes M n Y B)
    (gen : ∀ H, Closed M n X Y A B H → M.atPair H D E)
    (cx : M.mem C X) (kx : M.mem κ X) (ix : M.mem i X) :
    Throughout M D X (push C (push κ (M.env i))) ↔
      Throughout M E Y (push (M.app j C) (push (M.app j κ) (M.env (M.app j i)))) := by
  obtain ⟨r,hr⟩ := prepare M
  obtain ⟨a,ha⟩ := extra (off_adm M)
  obtain ⟨t,ht⟩ := extra (align_adm M)
  have z := hr (r+a+t) (by omega)
  refine carry p q e _ z.high ?_ cx kx ix
  intro U V K b
  have at5 := Wrote.toSlot (i := 0) (j := 5) (p := fun x => M.mem x D) (q := fun x => M.mem x E)
    (z.translate b nw l₀ r₀ gen) (by decide) (by decide) (by decide)
  have v := at5.and (ha _ (by omega) b)
  have g := (v.some 5 (by decide)).imp ((v.and (ht _ (by omega) b)).some 5 (by decide))
  have h := ((b.memAt 4 1 (by decide) (by decide)).imp g).all 4 (by decide)
  have allC := (((z.func b).and h).some 3 (by decide)).all 0 (by decide)
  exact ((b.memAt 1 0 (by decide) (by decide)).imp allC).all 1 (by decide)

end Bank
end IU13B1.Neeman
