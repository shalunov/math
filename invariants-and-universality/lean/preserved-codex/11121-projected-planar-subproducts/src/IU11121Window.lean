import IU11121PlanarSupport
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

def Window (V : ZFCModel.{0}) (r p a t : V.obj) :=
  ∀ z, V.mem z t ↔ V.mem z r ∧ ∃ w, V.atPair p z w ∧ V.mem w a

theorem window_iff (mp : V.Map p x y) (sub : V.sub r x) (win : Window V r p a t) (z) :
    V.mem z t ↔ V.mem z r ∧ V.mem (V.app p z) a := by
  rw [win]
  exact ⟨fun ⟨hz,w,eq,m⟩ => ⟨hz,(map_at mp eq).symm ▸ m⟩,
    fun ⟨hz,m⟩ => ⟨hz,_,(mp.2 _ (sub _ hz)).2,m⟩⟩

include H K' L'
theorem window_exists (hr : V.mem r b) (ha : V.mem a b') :
    ∃ t, V.mem t b ∧ Window V r p a t := by
  obtain ⟨d,md,pre⟩ := (L'.meas H K').2 _ ha
  obtain ⟨t,ht⟩ := intersection V.laws r d
  refine ⟨t,H.cap hr md ht,?_⟩
  intro z
  rw [ht,pre]
  have sub := (V.laws.power_spec x r).mp (H.alg.2.1.1 r hr)
  exact ⟨fun ⟨hz,hx,m⟩ => ⟨hz,_,(L'.mp.2 z hx).2,m⟩,
    fun ⟨hz,w,eq,m⟩ => ⟨hz,sub _ hz,(map_at L'.mp eq).symm ▸ m⟩⟩

def Blind (V : ZFCModel.{0}) (b' g r p J : V.obj) :=
  ∀ a, V.mem a J ↔ V.mem a b' ∧ ∃ t, Window V r p a t ∧ V.app g t = V.empty

theorem blind_exists (hr : V.mem r b) : ∃ J, Blind V b' g r p J := by
  obtain ⟨J,hJ⟩ := V.cut b' (push r (push p (push g (V.env V.empty))))
    (fun z => ∃ t, Window V (z 1) (z 2) (z 0) t ∧ V.atPair (z 3) t (z 4))
    (by unfold Window; int16410)
  refine ⟨J,fun a => (hJ a).trans ?_⟩
  constructor
  · rintro ⟨ha,t,win,nil⟩
    exact ⟨ha,t,win,map_at H.probability.2.1.choose_spec nil⟩
  rintro ⟨ha,t,win,nil⟩
  obtain ⟨d,md,w⟩ := window_exists H K' L' hr ha
  have eq := V.laws.ext _ _ fun z => (w z).trans (win z).symm
  exact ⟨ha,t,win,(null_iff H.probability (eq ▸ md)).mpr nil⟩

theorem blind_limit (hr : V.mem r b) (jj : Blind V b' g r p J)
    (mu : V.Map u V.omega J) (me : V.mem e b') (un : UnionSeq V.toSets u e) : V.mem e J := by
  obtain ⟨R,hR⟩ := V.relate V.omega b (push u (push r (V.env p)))
    (fun z => ∃ a, V.atPair (z 2) (z 0) a ∧ Window V (z 3) (z 4) a (z 1))
    (by unfold Window; int16410)
  obtain ⟨l,ml,sel⟩ := select hR (by
    intro n hn
    obtain ⟨a,ma,win⟩ := window_exists H K' L' hr ((jj _).mp (mu.2 n hn).1).1
    exact ⟨a,ma,_,(mu.2 _ hn).2,win⟩)
  have w (n) (hn : V.mem n V.omega) : Window V r p (V.app u n) (V.app l n) := by
    obtain ⟨a,eq,h⟩ := sel n hn
    exact (map_at mu eq).symm ▸ h
  obtain ⟨t,_,wt⟩ := window_exists H K' L' hr me
  have sub := (V.laws.power_spec x r).mp (H.alg.2.1.1 r hr)
  refine (jj _).mpr ⟨me,t,wt,H.union_zero ml ?_ ?_⟩
  · intro z
    rw [window_iff L'.mp sub wt,un]
    exact ⟨fun ⟨m,n,hn,h⟩ => ⟨n,hn,(window_iff L'.mp sub (w n hn) z).mpr ⟨m,h⟩⟩,
      fun ⟨n,hn,m⟩ => let u := (window_iff L'.mp sub (w n hn) z).mp m; ⟨u.1,n,hn,u.2⟩⟩
  intro n hn
  obtain ⟨_,a,win,nil⟩ := (jj _).mp (mu.2 n hn).1
  rw [V.laws.ext _ _ fun z => (w n hn z).trans (win z).symm]
  exact nil

end
end IU11121.Spectra
