import IU13BMountBankSpace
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

theorem Wrote.pin (p : Wrote b₀ p₁ p₂)
    (i : Nat) (a : i < 8) (na : M.mem j M.omega) :
    Wrote b₀ (fun Z v => p₁ Z (Function.update v i j))
      (fun Z v => p₂ Z (Function.update v i j)) := by
  have v : Wrote b₀ (fun _ e => e i = j) (fun _ e => e i = j) := by
    by_cases h : i = 2
    · subst i
      exact b₀.digit _ na
    exact Wrote.toSlot (i := 2) (p := fun x => x = j) (q := fun x => x = j)
      (b₀.digit _ na) (by decide) a h
  apply ((v.and p).some i a).congr
  · intro u _
    simp only [Function.update_self]
    exact ⟨fun ⟨_,_,e,g⟩ => e ▸ g,fun h => ⟨_,b₀.tx.trans _ b₀.tx.nat _ na,rfl,h⟩⟩
  intro u _
  simp only [Function.update_self]
  exact ⟨fun ⟨_,_,e,g⟩ => e ▸ g,fun h => ⟨_,b₀.ty.trans _ b₀.ty.nat _ na,rfl,h⟩⟩

theorem Ready.domain (z : Ready M m) (b : Book M X Y m U V K)
    (nw : M.mem n M.omega) (c : codes M n X A) (d : codes M n Y B) :
    Wrote b (Read M A) (Read M B) := by
  apply ((z.tuple b).pin 2 (by decide) nw).congr
  · intro v hv
    exact (tuple_iff b.tx.trans (hv 0 (by decide)) (b.tx.trans _ b.tx.nat _ nw)).trans (c _).symm
  intro v hv
  exact (tuple_iff b.ty.trans (hv 0 (by decide)) (b.ty.trans _ b.ty.nat _ nw)).trans (d _).symm

theorem Ready.atomRows (z : Ready M m) (b : Book M X Y m U V K)
    (nw : M.mem n M.omega) (u : M.mem i n) (v : M.mem j n) (p : Prop) :
    Wrote b (fun Z e => AtRow M Z i j p (e 0)) (fun Z e => AtRow M Z i j p (e 0)) := by
  have h := (z.row p b).pin 2 (by decide) (M.omega_ord.1 _ nw _ u)
  exact h.pin 3 (by decide) (M.omega_ord.1 _ nw _ v)

end Bank
end IU13B1.Neeman
