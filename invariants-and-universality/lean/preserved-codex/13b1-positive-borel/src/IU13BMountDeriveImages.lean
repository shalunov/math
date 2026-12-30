import IU13BMountDeriveBook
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

theorem all_under (e : Elementary M X Y j) (x : FiniteCore M X) (ty : M.isTrans Y)
    (kx : M.mem κ X) (ax : M.mem A X) (nw : M.mem n M.omega) (fix : M.app j n = n)
    (a : codes M n κ A) : codes M n (M.app j κ) (M.app j A) := by
  let v := fun i : Nat => if i = 3 then n else A
  have mem i (_ : i < 12) : M.mem (v i) X := by
    unfold v
    split
    · exact x.trans _ x.nat _ nw
    exact ax
  have test : Adm M (fun N s => AllRows M N (s 3) (s 12) (s 4)) :=
    ((member M 17 4).iff (adm_map_high M 3 12 17 (by decide) (by decide) (by decide))).all 17
  have q : AllRows M X n κ A ↔ AllRows M Y (M.app j n) (M.app j κ) (M.app j A) :=
    elementary_transfer_parameters e test 12 v kx mem
  rw [fix] at q
  exact (rows_iff (x.up e ty) nw (e.1.2 _ kx).1 (e.1.2 _ ax).1).mp
    (q.mp ((rows_iff x nw kx ax).mpr a))

theorem last_under (e : Elementary M X Y j) (x : FiniteCore M X) (ty : M.isTrans Y)
    (kx : M.mem κ X) (ax : M.mem A X) (sx : M.mem S X) (iw : M.mem i M.omega)
    (fix : ∀ n, M.mem n M.omega → M.app j n = n)
    (a : LastTwo M κ i S A) : LastTwo M (M.app j κ) i (M.app j S) (M.app j A) := by
  let v := fun z : Nat => if z = 3 then M.succ (M.succ i) else if z = 4 then A else
    if z = 5 then i else if z = 6 then M.succ i else S
  have sw := M.laws.infinity.1.2 _ iw
  have nw := M.laws.infinity.1.2 _ sw
  have mem z (_ : z < 12) : M.mem (v z) X := by
    unfold v
    split
    · exact x.trans _ x.nat _ nw
    split
    · exact ax
    split
    · exact x.trans _ x.nat _ iw
    split
    · exact x.trans _ x.nat _ sw
    exact sx
  have c := graphIn_adm_wide M 24 17 6 18 (by decide) (by decide) (by decide)
  have d := graphIn_adm_wide M 24 17 5 19 (by decide) (by decide) (by decide)
  have f := graphIn_adm_wide M 24 10 18 19 (by decide) (by decide) (by decide)
  have p := adm_map_high M 3 12 17 (by decide) (by decide) (by decide)
  have test : Adm M (fun N s => ColumnRows M N (s 12) (s 5) (s 6) (s 3) (s 10) (s 4)) :=
    ((member M 17 4).iff (p.and (((c.and (d.and f)).some 19).some 18))).all 17
  have q : ColumnRows M X κ i (M.succ i) (M.succ (M.succ i)) S A ↔
      ColumnRows M Y (M.app j κ) (M.app j i) (M.app j (M.succ i))
        (M.app j (M.succ (M.succ i))) (M.app j S) (M.app j A) :=
    elementary_transfer_parameters e test 12 v kx mem
  rw [fix _ iw,fix _ sw,fix _ nw] at q
  exact (columnRows_iff (x.up e ty) iw (e.1.2 _ kx).1 (e.1.2 _ sx).1 (e.1.2 _ ax).1).mp
    (q.mp ((columnRows_iff x iw kx sx ax).mpr a))

end Derived
end IU13B1.Neeman
