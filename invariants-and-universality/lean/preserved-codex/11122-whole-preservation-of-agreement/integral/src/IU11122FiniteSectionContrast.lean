import IU11122SectionEstimate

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

theorem small_le_weight (cx : Cut V.toSets x) (hd : 0 < D)
    (wt : Weight 1 D r) (no : ¬V.mem (frac 1 D) x) : V.sub x r := by
  intro t mt
  obtain ⟨i,j,_,pj,rfl⟩ := read_pos (cx.2.1 _ mt).1
  exact (wt _).mpr ⟨(cx.2.1 _ mt).1,(frac_lt pj hd).mpr (strict_cross cx pj hd mt no N.one_pos)⟩

theorem finite_section_contrast (pr : Probability V.toSets S c η) (pb : Probability V.toSets Y δ ν)
    (ma : V.Map α V.omega c) (mb : V.Map β V.omega δ) (mn : V.mem n V.omega)
    (mh : V.mem h c) (mv : V.mem v δ) (hl : 0 < L) (hk : 0 < K)
    (hit : V.mem (frac 1 K) (V.app ν v))
    (vert : ∀ z, V.mem z h → ∀ w, V.mem w δ → Misses V α β n z v w →
      ¬ V.mem (frac 1 (K*(L+L))) (V.app ν w))
    (hor : ∀ z, V.mem z v → ∀ w, V.mem w c → Misses V β α n z h w →
      V.mem (frac 1 L) (V.app η w)) : False := by
  obtain ⟨e,g,te,tg,eg,le,lg,se,sg⟩ := finite_section_matrix pr pb ma mb mn
  let T := K*(L+L)
  have ht : 0 < T := mul_pos hk (add_pos hl hl)
  obtain ⟨r,wr⟩ := low_set 1 T
  obtain ⟨q,wq⟩ := low_set 1 L
  have cr := weight_cut ht wr
  have cq := weight_cut hl wq
  obtain ⟨i,di,lo,_⟩ :=
    section_estimate (p:=V.empty) pr pb te le se ma mn mh mv cr (by
      intro z mz w mw missed
      exact ⟨fun _ => small_le_weight (pb.2.2.1 _ mw) ht wr (vert _ mz _ mw missed),
        fun no => (no rfl).elim⟩)
  obtain ⟨j,dj,_,hi⟩ :=
    section_estimate (p:=V.one) pb pr tg lg sg mb mn mv mh cq (by
      intro z mz w mw missed
      refine ⟨fun eq => (one_ne V.laws eq).elim,?_⟩
      intro _ t mt
      obtain ⟨pt,lt⟩ := (wq _).mp mt
      exact (pr.2.2.1 _ mw).2.2 _ _ pt (hor _ mz _ mw missed) lt)
  rw [eg.eq te tg mh mv] at hi
  have qh : V.mem (frac 1 (L+L)) q := (wq _).mpr ⟨positive N.one_pos (add_pos hl hl),
    (frac_lt (A:=1) (C:=1) (add_pos hl hl) hl).mpr (by simpa only [one_mul] using plus_incr L hl)⟩
  have mj := rect_member (pb.2.2.1 _ mv) cq dj hk (add_pos hl hl) hit qh
  rw [mul_one] at mj
  obtain ⟨a,b,pa,pb',am,bm⟩ := (rect_fraction (pr.2.2.1 _ mh) cr di N.one_pos ht).mp
    (lo rfl _ (hi (one_ne V.laws) _ mj))
  have top := measure_mono pr mh pr.1.2.1 ((V.laws.power_spec _ _).mp (pr.1.1 _ mh)) _ am
  have ab := ((inside_frac pb').mp ((pr.2.2.2.2.1 _).mp top)).2
  have lt := (frac_lt (A:=1*b) (C:=1) (mul_pos ht pa) ht).mp ((wr _).mp bm).2
  rw [one_mul,one_mul,mul_comm T a] at lt
  exact (times_lt ab ht).not_gt lt

end
end IU11122
