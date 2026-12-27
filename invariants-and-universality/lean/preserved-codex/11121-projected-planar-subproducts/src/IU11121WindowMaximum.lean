import IU11121Window
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
open IU11121.Extension IU11121.Forcing IU16410.CohenRealization
variable {b' c' f' g' : V.obj}
variable (H : Data V j x b c f g) (K' : Data V i y b' c' f' g') (L' : Lens V j x i y h p)

include K'
theorem choose_by_size (sub : V.sub J b') (empty : V.mem V.empty J)
    (closed : ∀ u e, V.Map u V.omega J → V.mem e b' → UnionSeq V.toSets u e → V.mem e J) :
    ∃ e, V.mem e J ∧ ∀ d, V.mem d J → V.sub (V.app g' d) (V.app g' e) := by
  obtain ⟨Q,q,hq⟩ := IU11122.ratio_codes V
  have mq := hq.2.1
  obtain ⟨_,mg⟩ := K'.probability.2.1
  obtain ⟨R,hR⟩ := V.relate V.omega J (push J (push g' (V.env q)))
    (fun s => ∀ z, V.atPair (s 4) (s 0) z →
      (∃ a l, V.mem a (s 2) ∧ V.atPair (s 3) a l ∧ V.mem z l) →
        ∃ w, V.atPair (s 3) (s 1) w ∧ V.mem z w) (by int16410)
  obtain ⟨u,mu,sel⟩ := select hR (by
    intro n _
    by_cases h : ∃ a, V.mem a J ∧ V.mem (V.app q n) (V.app g' a)
    · obtain ⟨a,ha,m⟩ := h
      exact ⟨a,ha,fun z eq _ => ⟨_,(mg.2 _ (sub _ ha)).2,map_at mq eq ▸ m⟩⟩
    refine ⟨V.empty,empty,?_⟩
    rintro z eq ⟨a,l,ha,eg,m⟩
    change V.atPair q n z at eq
    exact (h ⟨a,ha,by rw [map_at mq eq,map_at mg eg]; exact m⟩).elim)
  obtain ⟨e,me,un⟩ := union_event (V := V) K'.probability.1 (map_widen mu sub)
  refine ⟨e,closed _ _ mu me un,?_⟩
  intro d hd z mz
  obtain ⟨n,hn,rfl⟩ := hq.hits (K'.cut (sub _ hd)) mz
  obtain ⟨w,eq,mw⟩ := sel n hn _ (mq.2 _ hn).2 ⟨d,_,hd,(mg.2 _ (sub _ hd)).2,mz⟩
  exact IU11122.measure_mono K'.probability (sub _ (mu.2 _ hn).1) me
    (fun i h => (un i).mpr ⟨n,hn,h⟩) _ ((map_at mg eq).symm ▸ mw)

include H L'
theorem blind_max (hr : V.mem r b) (jj : Blind V b' g r p J) :
    ∃ e, V.mem e J ∧ ∀ d, V.mem d J → Stronger V.toSets g' d e := by
  have empty := (jj _).mpr ⟨event_empty K'.alg,V.empty,fun z =>
    ⟨fun m => (V.laws.empty_spec _ m).elim,
     fun ⟨_,_,_,m⟩ => (V.laws.empty_spec _ m).elim⟩,H.empty⟩
  obtain ⟨e,he,mx⟩ := choose_by_size K' (fun z m => ((jj z).mp m).1) empty
    (fun _ _ => blind_limit H K' L' hr jj)
  refine ⟨e,he,?_⟩
  intro d hd
  obtain ⟨me,a,wa,za⟩ := (jj _).mp he
  obtain ⟨md,t,wt,zt⟩ := (jj _).mp hd
  obtain ⟨w,mw,uw⟩ := event_cup K'.alg me md
  obtain ⟨v,mv,wv⟩ := window_exists H K' L' hr mw
  have sub := (V.laws.power_spec x r).mp (H.alg.2.1.1 r hr)
  have uv : UnionOf V.toSets a t v := by
    intro z
    rw [window_iff L'.mp sub wv,window_iff L'.mp sub wa,window_iff L'.mp sub wt,uw]
    tauto
  have ma : V.mem a b := by
    obtain ⟨a',m,h'⟩ := window_exists H K' L' hr me
    exact (V.laws.ext _ _ fun z => (h' z).trans (wa z).symm) ▸ m
  have zv := split_null V.laws H.probability mv ma za (by
    intro u mu du
    have su : V.sub u t := fun z m => ((uv _).mp ((du _).mp m).1).resolve_left ((du _).mp m).2
    have l := IU11122.measure_mono H.probability mu
      (show V.mem t b from by
        obtain ⟨t',m,h'⟩ := window_exists H K' L' hr md
        exact (V.laws.ext _ _ fun z => (h' z).trans (wt z).symm) ▸ m) su
    rw [zt] at l
    exact V.laws.ext _ _ fun z => ⟨l z,fun m => (V.laws.empty_spec z m).elim⟩)
  obtain ⟨u,du⟩ := difference V.laws d e
  have mu := K'.diff md me du
  have un : UnionOf V.toSets e u w := by
    intro z
    rw [uw,du]
    tauto
  exact ⟨u,du,IU11122.cancel_mass (K'.cut me) (K'.cut mu) (K'.cut mw)
    (K'.probability.2.2.2.2.2.1 _ _ _ me mu (fun z m n => ((du z).mp n).2 m) un)
    (mx _ ((jj _).mpr ⟨mw,v,wv,zv⟩))⟩

end
end IU11121.Spectra
