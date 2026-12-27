import IU11122SignedRowGuard

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b S c g Q K H R A B L U e t n x y q p i l r z u δ f : V.obj}

/-- A total decoder for an actual table of measurable events. Every
point has a uniquely determined raw row, even where that row fails. -/
structure RayTableDecoder (V : ZFCModel.{0}) (X b S c Q B z δ U f : V.obj) : Prop where
  cylinders : Rays V (V.power Q) δ
  zero : V.mem z S ∧ ZeroCut V z
  raw : Meas V.toSets X b (V.power Q) δ U
  formula : ∀ x, V.mem x X → RayEventRow V Q B x (V.app U x)
  member : ∀ x, V.mem x X → ∀ q, V.mem q (V.app U x) ↔ V.mem q Q ∧ V.mem x (V.app B q)
  outside : ∀ q, ¬ V.mem q Q → ∀ x, V.mem x X → ¬ V.mem q (V.app U x)
  validity : Observed V (V.power Q) δ (SignedCut V)
  guard : Observed V X b (fun x => SignedCut V (V.app U x))
  total : Meas V.toSets X b S c f
  valid : ∀ x, V.mem x X → SignedCut V (V.app U x) → V.app f x = V.app U x
  invalid : ∀ x, V.mem x X → ¬ SignedCut V (V.app U x) → V.app f x = z

theorem ray_table_decoder (sig : Sigma V.toSets X b)
    (hs : ∀ y, V.mem y S ↔ SignedCut V y) (rc : Rays V S c)
    (sq : ∀ q, V.mem q Q ↔ SignedQ V q) (mb : V.Map B Q b)
    (mz : V.mem z S) (zero : ZeroCut V z) :
    ∃ δ U f, RayTableDecoder V X b S c Q B z δ U f := by
  obtain ⟨δ,rd⟩ := signed_borel V (V.power Q)
  obtain ⟨U,mu,rows⟩ := ray_event_row_graph V X Q B
  have raw := ray_event_row_meas sig rd mb mu rows
  have validity := obs_signed_pool sq rd
  have guard := pull_observed raw validity
  obtain ⟨f,mf,rule⟩ := guard_ray_graph hs mz mu
  have meas := guard_ray_meas sig rc rd raw guard mf rule
  exact ⟨δ,U,f,rd,⟨mz,zero⟩,raw,rows,fun x mx => ray_event_row_iff mb (rows x mx),
    fun q no x mx hit => no (((rows x mx q).mp hit).1),validity,guard,meas,
    fun x mx => (rule x mx).1,fun x mx => (rule x mx).2⟩

end
end IU11122
