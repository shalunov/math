import IU11122UniformWindow

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable {δ α β : V.obj}

theorem top_window_remainder (pr : Probability V.toSets Y δ ν) (ma : V.mem a δ)
    (me : V.mem e δ) (mw : V.mem w δ) (se : V.sub e a) (sw : V.sub w a)
    (dis : Disjoint V.toSets e w) (hd : 0 < D) (hm : 0 < M) (large : D+D < M)
    (hit : V.mem (frac (idx V (V.app ν a) M) M) (V.app ν e)) :
    ¬ V.mem (frac 1 D) (V.app ν w) := by
  intro miss
  obtain ⟨d,dif⟩ := difference V.laws a w
  have md := pr.1.2.2.1 _ _ _ ma mw dif
  have ed : V.sub e d := fun z m => (dif _).mpr ⟨se _ m,dis z m⟩
  have hi := below_max (pr.2.2.1 _ md) hm (measure_mono pr me md ed _ hit)
  have cw := pr.2.2.1 _ mw
  have lo := below_max cw hm (A:=1+1) (cw.2.2 _ _ (positive (add_pos N.one_pos N.one_pos) hm)
    miss ((frac_lt hm hd).mpr (by simpa only [add_mul,one_mul] using large)))
  have ad : Add V.toSets (V.app ν d) (V.app ν w) (V.app ν a) := by
    apply pr.2.2.2.2.2.1 _ _ _ md mw (fun z m h => ((dif _).mp m).2 h)
    intro z
    rw [dif z]
    have := sw z
    tauto
  have bound := (sum_grid (pr.2.2.1 _ md) cw (pr.2.2.1 _ ma) ad hm).1
  exact (plus_incr (idx V (V.app ν a) M+1) N.one_pos).not_ge (by
    rw [add_assoc]
    exact (add_le_add hi lo).trans bound)

theorem missed_window (pr : Probability V.toSets Y δ ν) (ma : V.mem a δ)
    (mn : V.mem n V.omega) (mal : V.Map α V.omega c)
    (axis : ∀ i, V.mem i V.omega → ∀ z,
      V.mem z (V.app α i) ↔ V.mem z S ∧ ActiveTag V q H l z i)
    (hd : 0 < D) (hm : 0 < M) (large : D+D < M)
    (mz : V.mem z S)
    (hit : PrefixHit V δ ν a f q H U l (frac (idx V (V.app ν a) M) M) z n)
    (mw : V.mem w δ) (miss : Misses V α f n z a w) :
    ¬ V.mem (frac 1 D) (V.app ν w) := by
  obtain ⟨W,_,⟨sub,e,v,me,edge,mem,read⟩,active⟩ := hit
  obtain ⟨_,map⟩ := pr.2.1
  rw [← map_at map edge] at mem
  refine top_window_remainder pr ma me mw (fun _ m => ((read _).mp m).2)
    (fun _ m => ((miss _).mp m).1) ?_ hd hm large mem
  intro t mt mt'
  obtain ⟨⟨i,mi,j,ej,mj⟩,_⟩ := (read t).mp mt
  have io := V.omega_ord.1 _ mn _ (sub i mi)
  exact ((miss t).mp mt').2 _ _ _ (sub _ mi) (mal.2 _ io).2 ej
    ((axis _ io z).mpr ⟨mz,active i io mi⟩) mj

end
end IU11122
