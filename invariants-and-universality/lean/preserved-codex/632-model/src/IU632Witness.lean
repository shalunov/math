import IU632Embeddings
import IU632Trees
import IU632QtoC
import IU632CtoQC

open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

theorem chan_meehan_10_7 (ad : AD M) :
    hits M.mem (quot M) (fun a => M.mem a (quot M)) :=
  by
    obtain ⟨g,hg,bij⟩ := chan_meehan_10_6 M
    exact post_hits (chan_meehan_orbits ad) ⟨g,hg,fun y hy => (bij y hy).exists⟩

/-- One internal graph with the required product range on every full subfamily. -/
theorem fixedJ (M : Model.{u}) (ad : AD M) :
    FixedJ M.mem M.omega (cantor M) (quot M) :=
  ⟨model_data M,post_hits (post_hits (chan_meehan_10_7 ad) (q_to_c M)) (c_to_qc M)⟩

end InvariantsUniversality.Chapter6.InternalJ
