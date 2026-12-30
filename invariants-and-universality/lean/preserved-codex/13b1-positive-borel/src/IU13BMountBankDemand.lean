import IU13BMountBankOff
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

def Demand (M : ZFCModel.{0}) (D : M.obj) : Pred M :=
  fun Z v => ∃ f, M.mem f Z ∧ Tuple M Z f (v 1) ∧
    ∀ k, M.mem k Z → M.mem k (v 1) →
      (∃ t, M.mem t Z ∧ M.mem t D ∧ Off M Z (v 0) (v 2) k t) →
      (∃ t, M.mem t Z ∧ (M.mem t D ∧ Off M Z (v 0) (v 2) k t) ∧ Aligned M Z t (v 2) f k)

theorem Ready.func (z : Ready M m) (b : Book M X Y m U V K) :
    Wrote b (fun Z v => Tuple M Z (v 3) (v 1)) (fun Z v => Tuple M Z (v 3) (v 1)) := by
  have u := ((b.eqAt 2 1 (by decide) (by decide)).and (z.tuple b)).some 2 (by decide)
  apply (((b.eqAt 0 3 (by decide) (by decide)).and u).some 0 (by decide)).congr
  all_goals
    intro v hv
    simp only [Function.update_self,Function.update_of_ne (by decide : 3 ≠ (0 : Nat)),
      Function.update_of_ne (by decide : 1 ≠ (2 : Nat)),
      Function.update_of_ne (by decide : 1 ≠ (0 : Nat)),
      Function.update_of_ne (by decide : 0 ≠ (2 : Nat)),TupTest]
    constructor
    · rintro ⟨_,_,rfl,_,_,rfl,e⟩
      exact e
    exact fun e => ⟨_,hv 3 (by decide),rfl,_,hv 1 (by decide),rfl,e⟩

theorem demand_transfer (p : Local M X) (q : Local M Y) (e : Elementary M X Y j)
    (nw : M.mem n M.omega) (l₀ : codes M n X A) (r₀ : codes M n Y B)
    (gen : ∀ H, Closed M n X Y A B H → M.atPair H D E)
    (cx : M.mem C X) (kx : M.mem κ X) (ix : M.mem i X) :
    Demand M D X (push C (push κ (M.env i))) ↔
      Demand M E Y (push (M.app j C) (push (M.app j κ) (M.env (M.app j i)))) := by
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
  exact ((z.func b).and h).some 3 (by decide)

end Bank
end IU13B1.Neeman
