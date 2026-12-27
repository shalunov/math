import IU11121FreshCells
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive.Fresh

noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem estimate (pr : Probability V.toSets x b μ) (mono : Mono V b μ) (plus : Plus V)
    (mU : V.Map U V.omega b) (mA : V.Map A V.omega b) (hr : V.mem r b) (hb : V.mem B b)
    (fn : ∀ n, V.mem n V.omega → ∀ u, V.sub u n → V.mem u L)
    (hE : V.mem E b) (guard : Guard V x L μ U A q E) (hF : V.mem F b)
    (win : Window V V.omega U A E F) (law : LocalBound V x b μ U A B L q r) :
    Compare V μ B F r := by
  obtain ⟨c,hc,cc⟩ := cap_event pr.1 hb hE
  have cb : V.sub c B := fun z hz => ((cc z).mp hz).1
  have ce : V.sub c E := fun z hz => ((cc z).mp hz).2
  have st : Stable V x B U c := by
    intro z y hz hy bb eq
    rw [cc,cc,guard,guard]
    refine and_congr bb (and_congr (iff_of_true hz hy) (forall_congr' fun u =>
      imp_congr_right fun _ => ?_))
    exact imp_congr (forall_congr' fun i => forall_congr' fun a =>
      imp_congr_right fun _ => imp_congr_right fun ia => eq i a ia) Iff.rfl
  obtain ⟨t,ht⟩ := V.relate V.omega b (push U (push A (V.env c)))
    (fun z => Window V (z 0) (z 2) (z 3) (z 4) (z 1)) (by unfold Window; sets16410)
  change V.Rel V.omega b t (fun n d => Window V n U A c d) at ht
  obtain ⟨p,mp,hp⟩ := select ht (fun n hn => window_event pr.1 hc mU mA (V.omega_ord.1 n hn))
  have eq (n) (hn : V.mem n V.omega) :=
    (window_iff mU mA (V.omega_ord.1 n hn)).mp (hp n hn)
  have inc : Inc V.toSets p := by
    intro n hn z hz
    obtain ⟨zc,i,hi,hi'⟩ := (eq n hn z).mp hz
    exact (eq _ (V.laws.infinity.1.2 n hn) z).mpr
      ⟨zc,i,(V.mem_succ n i).mpr (.inl hi),hi'⟩
  obtain ⟨d,_,df⟩ := cap_event pr.1 hb hF
  obtain ⟨e,he,er⟩ := cap_event pr.1 hb hr
  have un : UnionSeq V.toSets p d := by
    intro z
    rw [df,(window_iff mU mA (fun _ h => h)).mp win]
    constructor
    · rintro ⟨zb,ze,i,hi,zi⟩
      have hs := V.laws.infinity.1.2 i hi
      exact ⟨_,hs,(eq _ hs z).mpr ⟨(cc z).mpr ⟨zb,ze⟩,i,(V.mem_succ _ _).mpr (.inr rfl),zi⟩⟩
    rintro ⟨n,hn,hz⟩
    obtain ⟨zc,i,hi,zi⟩ := (eq n hn z).mp hz
    exact ⟨cb _ zc,ce _ zc,i,V.omega_ord.1 _ hn _ hi,zi⟩
  apply (compare_iff pr hb hF hr df er).mpr
  intro z hz
  obtain ⟨n,hn,zn⟩ := (pr.2.2.2.2.2.2 p d mp inc un z).mp hz
  obtain ⟨v,hv,wv⟩ := window_event pr.1 hE mU mA (V.omega_ord.1 n hn)
  have cmp := prefix_bound pr mono plus mU mA hr hn (fn n hn) guard hv wv law hc cb ce st
  have cv : Cap V c v (V.app p n) := by
    intro y
    rw [eq n hn,(window_iff mU mA (V.omega_ord.1 n hn)).mp wv]
    exact and_congr_right fun yc => (and_iff_right (ce _ yc)).symm
  obtain ⟨l,hl,lc⟩ := cap_event pr.1 hc hr
  have le : V.sub l e := fun y h =>
    (er y).mpr ⟨cb _ ((lc y).mp h).1,((lc y).mp h).2⟩
  exact mono _ _ hl he le z ((compare_iff pr hc hv hr cv lc).mp cmp _ zn)

end
end IU11121.Spectra.Recursive.Fresh
