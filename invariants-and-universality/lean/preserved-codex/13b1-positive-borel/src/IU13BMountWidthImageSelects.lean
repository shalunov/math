import IU13BMountWidthFreeDemand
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
open Los
theorem image_selects (p : Local M X) (q : Local M Y) (e : Elementary M X Y j)
    (dx : M.mem δ X)
    (closed : ∀ κ, M.mem κ δ → ∀ f, M.Map f κ X → M.mem f X)
    (kd : M.mem κ (M.app j δ)) : Los.Selects M Y κ := by
  intro n nw V v E gen i hi C c
  obtain ⟨U,u⟩ := M.map_space n X
  obtain ⟨D,_,h⟩ := least_closed_factors v u v gen
  obtain ⟨du,ev,_⟩ := project_right u v h
  have iw := M.omega_ord.1 _ nw _ hi
  have ix := p.trans _ p.nat _ iw
  have old : Throughout M D X (push δ (push δ (M.env i))) := by
    intro a ax ad T tx
    exact arbitrary_demand p nw hi (fun _ r => (u _).mp (du _ r)) tx ax (closed a ad)
  have new := (throughout_transfer p q e nw u v h dx dx ix).mp old
  rw [fix_nat p q e iw] at new
  have ky := q.trans _ (e.1.2 _ dx).1 _ kd
  exact resolve_demand q nw hi ky (fun _ r => (v _).mp (ev _ r)) c
    (new κ ky kd C (q.rows _ nw _ c.family))

theorem ranks_select (cf : M.Cofinality μ μ) (wm : M.mem M.omega μ) (lev : levels M μ V)
    (dm : M.mem δ μ) (e : Elementary M (M.app V μ) Y j) (ty : M.isTrans Y)
    (kd : M.mem κ (M.app j δ)) : Los.Selects M Y κ := by
  have p := (initial cf wm lev).toLocal
  exact image_selects p (p.up e ty) e (lev.ordinals cf.1.1 (at_top _ _) _ dm)
    (fun _ h => sequences cf wm lev (cf.1.1.1 _ dm _ h)) kd
end Bank
end IU13B1.Neeman
