import IU11121FreshLaw
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

open IU11121.Forcing
theorem sigma_empty (sig : Sigma V.toSets i b) : V.mem V.empty b :=
  sig.2.2.1 _ _ _ sig.2.1 sig.2.1 (fun _ =>
    ⟨fun h => (V.laws.empty_spec _ h).elim,fun h => (h.2 h.1).elim⟩)

theorem sigma_cup (sig : Sigma V.toSets i b) (ma : V.mem a b) (md : V.mem d b)
    (un : UnionOf V.toSets a d t) : V.mem t b := by
  obtain ⟨r,dr⟩ := difference V.laws i a
  obtain ⟨q,dq⟩ := difference V.laws r d
  have sm := fun {z} (h : V.mem z b) => (V.laws.power_spec i z).mp (sig.1 _ h)
  refine sig.2.2.1 _ _ _ sig.2.1 (sig.2.2.1 _ _ _ (sig.2.2.1 _ _ _ sig.2.1 ma dr) md dq) ?_
  intro z
  rw [un,dq,dr]
  have h := sm ma z
  have g := sm md z
  tauto

theorem intermediate_ray (bi : BorelI V.toSets i b) (hx : V.mem x i)
    (hy : V.mem y i) (lt : LT V.toSets x y) :
    ∃ q e, V.mem q y ∧ V.mem e b ∧ ¬ V.mem x e ∧ ∀ z, V.mem z i → V.mem q z → V.mem z e := by
  obtain ⟨o,_,inside⟩ := bi.1
  have cx := ((inside _).mp hx).1
  obtain ⟨cy,_,sy,_⟩ := (inside _).mp hy
  obtain ⟨q,hq,no⟩ := (cut_strict cx cy).mp lt
  obtain ⟨pq,r,hr,l⟩ := cy.2.1 q hq
  obtain ⟨A,B,ha,hb,rfl⟩ := read_pos (cy.2.1 r hr).1
  obtain ⟨w,wt⟩ := low_set A B
  have cw := weight_cut hb wt
  have miss : ¬ V.mem (frac A B) w := by
    intro m
    exact lt_irrefl _ ((frac_lt hb hb).mp ((wt _).mp m).2)
  have sw : V.sub w y := fun z m => cy.2.2 z _ ((wt _).mp m).1 hr ((wt _).mp m).2
  have mw := (inside _).mpr ⟨cw,weight_pos ha hb wt,fun _ l => sy _ (sw _ l),
    fun eq => miss (eq.symm ▸ sy _ hr)⟩
  have xw := (cut_strict cx cw).mpr ⟨q,(wt _).mpr ⟨pq,l⟩,no⟩
  obtain ⟨a,ray⟩ := ray_at V i w
  obtain ⟨e,de⟩ := difference V.laws i a
  have sig := bi.2.1
  refine ⟨_,e,hr,sig.2.2.1 _ _ _ sig.2.1 (bi.2.2.1 _ ⟨w,mw,ray⟩) de,
    fun h => ((de _).mp h).2 ((ray _).mpr ⟨hx,xw⟩),?_⟩
  intro z hz m
  exact (de _).mpr ⟨hz,fun h => miss (((ray _).mp h).2.1 _ m)⟩

theorem singleton_event (bi : BorelI V.toSets i b) (hx : V.mem x i) :
    V.mem (V.singleton x) b := by
  obtain ⟨Q,q,rat⟩ := IU11122.ratio_codes V
  have mq := rat.2.1
  obtain ⟨R,hr⟩ := V.relate V.omega b (push x (push b (push i (V.env q))))
    (fun s => ¬ V.mem (s 2) (s 1) ∧
      ∀ r a, V.atPair (s 5) (s 0) r → V.mem a (s 3) → ¬ V.mem (s 2) a →
        (∀ z, V.mem z (s 4) → V.mem r z → V.mem z a) →
        ∀ z, V.mem z (s 4) → V.mem r z → V.mem z (s 1)) (by int16410)
  obtain ⟨f,mf,val⟩ := select hr (by
    intro n _
    by_cases h : ∃ a, V.mem a b ∧ ¬ V.mem x a ∧
        ∀ z, V.mem z i → V.mem (V.app q n) z → V.mem z a
    · obtain ⟨a,m,l,h⟩ := h
      exact ⟨a,m,l,fun r _ eq _ _ _ z hz e => h z hz ((map_at mq eq).symm ▸ e)⟩
    refine ⟨V.empty,sigma_empty bi.2.1,V.laws.empty_spec _,?_⟩
    intro r a eq ma na all
    change V.atPair q n r at eq
    exact (h ⟨a,ma,na,fun z m t => all z m (map_at mq eq ▸ t)⟩).elim)
  obtain ⟨u,mu,un⟩ := union_event (V := V) bi.2.1 mf
  obtain ⟨r,ray⟩ := ray_at V i x
  obtain ⟨d,dd⟩ := difference V.laws i r
  have sig := bi.2.1
  refine sig.2.2.1 _ _ _ (sig.2.2.1 _ _ _ sig.2.1 (bi.2.2.1 _ ⟨x,hx,ray⟩) dd) mu ?_
  intro y
  rw [singleton_iff V.laws,dd,ray,un]
  constructor
  · rintro rfl
    exact ⟨⟨hx,fun h => h.2.2 rfl⟩,fun ⟨n,hn,m⟩ => (val n hn).1 m⟩
  rintro ⟨⟨hy,l⟩,no⟩
  by_contra ne
  obtain ⟨_,_,io⟩ := id bi.1
  have cy := ((io _).mp hy).1
  have sub := (cut_total ((io _).mp hx).1 cy).resolve_right (fun h => l ⟨hy,h,ne⟩)
  obtain ⟨z,a,zy,ma,na,all⟩ := intermediate_ray bi hx hy ⟨sub,Ne.symm ne⟩
  obtain ⟨n,hn,rfl⟩ := rat.hits cy zy
  exact no ⟨n,hn,(val _ hn).2 _ _ (mq.2 _ hn).2 ma na all y hy zy⟩

end
end IU11121.Spectra
