import IU11121RowsControls
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


variable {U' : W.obj}
variable (R : RandomOver V W k) (P : Data V R.bits R.space R.events c f R.ν)
include P

theorem match_finitely (arr : ArrayBit R U') (hit : W.mem (R.old a) R.G)
    (fin : FiniteSubset V.toSets u R.bits) :
    ∃ y, V.mem y a ∧ ∀ i, V.mem i u → W.app U' (R.old i) = R.old (V.app y i) := by
  obtain ⟨B,sp⟩ := V.map_space u V.two
  have fb := finite_space (V := V) fin.2 sp
  have ne := (number_pos fb).mp (space_pos (V := V) fin.2 sp)
  obtain ⟨n,mn,eq⟩ := fb
  obtain ⟨h,mh,oh⟩ := onto_of_small (ZFCModel.trans (M := V)
    (small_of_equinum eq) (sub_bound (V.omega_ord.1 _ mn))) ne
  obtain ⟨r,hr⟩ := V.relate V.omega R.events (push h (push R.space (V.env u)))
    (fun s => ∃ w, V.atPair (s 2) (s 0) w ∧ ∀ y, V.mem y (s 1) ↔ V.mem y (s 3) ∧
      ∀ i, V.mem i (s 4) → ∃ z, V.atPair y i z ∧ V.atPair w i z) (by sets16410)
  have row (m) (mm : V.mem m V.omega) := (sp _).mp (mh.2 _ mm).1
  obtain ⟨d,md,ev⟩ := select hr (by
    intro m mm
    obtain ⟨e,me,cy,_⟩ := cylinder P.alg fin (row m mm)
    refine ⟨e,me,_,(mh.2 _ mm).2,?_⟩
    intro y
    exact (cy _).trans (and_congr_right fun my => forall_congr' fun i => forall_congr' fun mi =>
      ⟨fun h => ⟨_,(((P.alg.1 _).mp my).2 _ (fin.1 _ mi)).2,
        h.symm ▸ ((row _ mm).2 _ mi).2⟩,fun ⟨_,e1,e2⟩ =>
          (map_at ((P.alg.1 _).mp my) e1).trans (map_at (row _ mm) e2).symm⟩))
  have cy (m) (mm : V.mem m V.omega) :
      Cylinder V.toSets R.space u (V.app h m) (V.app d m) := by
    obtain ⟨w,hw,all⟩ := ev _ mm
    change V.atPair h m w at hw
    intro y
    exact (all y).trans (and_congr_right fun my => forall_congr' fun i => forall_congr' fun mi =>
      ⟨fun ⟨_,e1,e2⟩ => (map_at ((P.alg.1 _).mp my) e1).trans
        (map_at (row _ mm) ((map_at mh hw).symm ▸ e2)).symm,
       fun he => ⟨_,(((P.alg.1 _).mp my).2 _ (fin.1 _ mi)).2,
         (map_at mh hw) ▸ he.symm ▸ ((row _ mm).2 _ mi).2⟩⟩)
  have un : UnionSeq V.toSets d R.space := by
    intro y
    refine ⟨?_,fun ⟨i,mi,hd⟩ => P.sub (md.2 _ mi).1 _ hd⟩
    intro my
    obtain ⟨q,mq,hq⟩ := restrict_map (V := V) ((P.alg.1 _).mp my) fin.1
    obtain ⟨m,mm,eq⟩ := oh _ ((sp _).mpr mq)
    exact ⟨m,mm,(cy m mm _).mpr ⟨my,fun i mi => by rw [eq,hq i mi]⟩⟩
  obtain ⟨m,mm,hm⟩ := (test_union R P md un).mp
    (above_set R P hit P.alg.2.1.2.1 (P.sub (in_ground R hit).1))
  have ex : ∃ y, V.mem y a ∧ V.mem y (V.app d m) :=
    by_contra fun no => no_separation R P hit hm (fun z mz dz => no ⟨z,mz,dz⟩)
  obtain ⟨y,ma,my⟩ := ex
  refine ⟨y,ma,?_⟩
  intro i mi
  rw [((cy _ mm _).mp my).2 _ mi]
  apply (arr.2 _ _ (fin.1 _ mi) ((row _ mm).2 _ mi).1).mpr
  obtain ⟨b,mb,bit⟩ := Forcing.bit_event V.laws R.product (fin.1 _ mi) ((row _ mm).2 _ mi).1
  exact ⟨b,above_set R P hm mb (fun z mz => (bit _).mpr
    ⟨((cy _ mm z).mp mz).1,((cy _ mm z).mp mz).2 _ mi⟩),bit⟩

end
end IU11121.Spectra.FreshRows
