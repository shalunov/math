import IU13BMountBankDiagonalOfPair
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

theorem image_function (p : Local M X) (q : Local M Y) (e : Elementary M X Y j)
    (fx : M.mem f X) (ax : M.mem A X) (m : M.Map f A X) :
    M.Map (M.app j f) (M.app j A) Y :=
  (tuple_iff q.trans (e.1.2 _ fx).1 (e.1.2 _ ax).1).mp
    ((e.transfer3 (tuple_adm M) fx fx ax).mp ((tuple_iff p.trans fx ax).mpr m))

theorem image_columns (p : Local M X) (q : Local M Y) (e : Elementary M X Y j)
    (nw : M.mem n M.omega) (kx : M.mem κ X) (c : Columns M X κ n C) :
    Columns M Y (M.app j κ) n (M.app j C) := by
  have cx := p.rows _ nw _ c.family
  have g := image_function p q e cx (p.trans _ p.nat _ nw) c.family
  rw [fix_nat p q e nw] at g
  refine ⟨g,?_⟩
  intro i hi
  have v := e.atPair p.trans q.trans cx (c.family.2 _ hi).2
  rw [fix_nat p q e (M.omega_ord.1 _ nw _ hi)] at v
  rw [map_at g v]
  exact image_function p q e (c.family.2 _ hi).1 kx (c.functions _ hi)

theorem select_down (p : Local M X) (q : Local M Y) (e : Elementary M X Y j)
    (kx : M.mem κ X) (sel : Los.Selects M Y (M.app j κ)) : Los.Selects M X κ := by
  intro n nw U u D gen i hi C c
  obtain ⟨V,v⟩ := M.map_space n Y
  obtain ⟨E,h,_⟩ := least_closed_factors u v u gen
  obtain ⟨du,ev,s⟩ := project_right u v h
  have a := image_columns p q e nw kx c
  have r := demand q nw hi (e.1.2 _ kx).1 (fun _ t => (v _).mp (ev _ t)) (sel _ nw _ v _ s _ hi) a
  have iw := M.omega_ord.1 _ nw _ hi
  have z := demand_transfer p q e nw u v h (p.rows _ nw _ c.family) kx (p.trans _ p.nat _ iw)
  rw [fix_nat p q e iw] at z
  exact resolve_demand p nw hi kx (fun _ t => (u _).mp (du _ t)) c (z.mpr r)

end Bank
end IU13B1.Neeman
