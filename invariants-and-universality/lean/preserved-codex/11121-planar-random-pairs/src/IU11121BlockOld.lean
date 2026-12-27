import IU11121BlockIndex
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {W : ZFCModel.{0}} (R : RandomOver V W k) (G : Data V R.bits R.space R.events c f R.ν)

theorem lift_mem (a z : V.obj) : W.mem (R.old z) (R.old a) ↔ V.mem z a := by
  rw [R.membership]
  exact ⟨fun ⟨_,m,e⟩ => R.inj _ _ e ▸ m,fun h => ⟨_,h,rfl⟩⟩

theorem lift_pair (a z : V.obj) : R.old (V.pair a z) = W.pair (R.old a) (R.old z) := by
  apply W.laws.ext
  intro t
  rw [R.membership,W.laws.pair_spec]
  constructor
  · rintro ⟨l,m,rfl⟩
    exact ((V.laws.pair_spec _ _ _).mp m).imp (congrArg R.old) (congrArg R.old)
  rintro (rfl|rfl)
  · exact ⟨a,(V.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩
  exact ⟨z,(V.laws.pair_spec _ _ _).mpr (.inr rfl),rfl⟩

theorem lift_ordered (a z : V.obj) :
    R.old (V.ordered a z) = W.ordered (R.old a) (R.old z) := by
  unfold Sets.ordered Sets.singleton
  rw [lift_pair,lift_pair,lift_pair]

theorem lift_empty : R.old V.empty = W.empty := by
  apply W.laws.ext
  intro z
  rw [R.membership]
  exact iff_of_false (fun ⟨_,m,_⟩ => V.laws.empty_spec _ m) (W.laws.empty_spec z)

theorem lift_succ (a : V.obj) : R.old (V.succ a) = W.succ (R.old a) := by
  apply W.laws.ext
  intro z
  rw [R.membership,W.mem_succ,R.membership]
  constructor
  · rintro ⟨t,m,rfl⟩
    exact ((V.mem_succ _ _).mp m).imp (fun h => ⟨_,h,rfl⟩) (congrArg R.old)
  rintro (⟨t,m,rfl⟩|rfl)
  · exact ⟨_,(V.mem_succ _ _).mpr (.inl m),rfl⟩
  exact ⟨a,(V.mem_succ _ _).mpr (.inr rfl),rfl⟩

theorem lift_two : R.old V.two = W.two := by
  change R.old (V.succ (V.succ V.empty)) = W.succ (W.succ W.empty)
  rw [lift_succ,lift_succ,lift_empty]

theorem lift_omega : R.old V.omega = W.omega := by
  have sub : W.sub W.omega (R.old V.omega) := by
    apply W.laws.infinity.2
    refine ⟨by rw [← lift_empty R,lift_mem]; exact V.laws.infinity.1.1,?_⟩
    intro z hz
    obtain ⟨n,hn,rfl⟩ := (R.membership _ _).mp hz
    rw [← lift_succ R,lift_mem]
    exact V.laws.infinity.1.2 _ hn
  apply sub_eq (V := W) _ sub
  intro z hz
  by_contra no
  obtain ⟨a,df⟩ := difference W.laws (R.old V.omega) W.omega
  obtain ⟨t,m,low⟩ := W.laws.foundation a (fun e =>
    W.laws.empty_spec z (e ▸ (df _).mpr ⟨hz,no⟩))
  obtain ⟨mt,nt⟩ := (df t).mp m
  obtain ⟨n,hn,rfl⟩ := (R.membership _ _).mp mt
  rcases V.pred _ hn with rfl|⟨v,hv,rfl⟩
  · rw [lift_empty] at nt
    exact nt W.laws.infinity.1.1
  rw [lift_succ] at nt low
  exact low _ ((W.mem_succ _ _).mpr (.inr rfl)) ((df _).mpr
    ⟨(lift_mem R _ _).mpr hv,fun hv => nt (W.laws.infinity.1.2 _ hv)⟩)

theorem lift_edge (f a v : V.obj) :
    W.atPair (R.old f) (R.old a) (R.old v) ↔ V.atPair f a v := by
  unfold Sets.atPair
  rw [← lift_ordered R,lift_mem]

theorem lift_map (mf : V.Map f a b) :
    W.Map (R.old f) (R.old a) (R.old b) ∧
    ∀ z, V.mem z a → W.app (R.old f) (R.old z) = R.old (V.app f z) := by
  have eval (z) (hz : V.mem z a) : W.app (R.old f) (R.old z) = R.old (V.app f z) := by
    apply W.laws.application _ _ _ ((lift_edge R _ _ _).mpr (mf.2 _ hz).2)
    intro y e
    obtain ⟨t,ht,et⟩ := (R.membership f _).mp e
    obtain ⟨u,hu,rfl⟩ := mf.1 t ht
    rw [lift_ordered] at et
    obtain ⟨eq,eq'⟩ := ordered_inj (M := W) et
    obtain rfl := R.inj _ _ eq
    exact eq'.symm
  refine ⟨⟨?_,?_⟩,eval⟩
  · intro t ht
    obtain ⟨l,hl,rfl⟩ := (R.membership _ _).mp ht
    obtain ⟨z,hz,rfl⟩ := mf.1 l hl
    exact ⟨_,(lift_mem R _ _).mpr hz,by rw [eval _ hz,lift_ordered]⟩
  intro t ht
  obtain ⟨z,hz,rfl⟩ := (R.membership _ _).mp ht
  rw [eval _ hz,lift_mem,lift_edge]
  exact mf.2 z hz

end
end IU11121.ProductSpace
