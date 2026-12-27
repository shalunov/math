import IU11121Rescale
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

theorem grid_sum (cx : Cut V.toSets x) (cy : Cut V.toSets y) (cz : Cut V.toSets z) (k l : N V)
    (lo : ∀ m, 0 < m → idx V x m+idx V y m ≤ idx V z m+k)
    (hi : ∀ m, 0 < m → idx V z m ≤ idx V x m+idx V y m+l) : Add V.toSets x y z := by
  by_cases hx : x = V.empty
  · subst x
    refine .inl ⟨rfl,small_eq cy cz k l ?_⟩
    intro m hm
    have h := And.intro (lo m hm) (hi m hm)
    rwa [idx_zero V hm cx,zero_add] at h
  by_cases hy : y = V.empty
  · subst y
    refine .inr (.inl ⟨rfl,small_eq cx cz k l ?_⟩)
    intro m hm
    have h := And.intro (lo m hm) (hi m hm)
    rwa [idx_zero V hm cy,add_zero] at h
  have sub := reflect_sub cx cz k (fun m hm =>
    (le_add_of_nonneg_right (N.nonneg _)).trans (lo m hm))
  refine .inr (.inr ⟨hx,hy,fun e => hx (empty_bound (V := V) (e ▸ sub)),?_⟩)
  intro r
  constructor
  · intro h
    have pr := (cz.2.1 _ h).1
    refine ⟨pr,?_⟩
    obtain ⟨a,b,_,bp,rfl⟩ := read_pos pr
    obtain ⟨m,hm,lt⟩ := reflects_grid cz h bp (fun m => idx V x m+idx V y m) l hi
    exact grid_witness cx cy hm bp lt
  · exact fun h => witness_to_cut cx cy cz k lo h.1 h.2

structure Data (V : ZFCModel.{0}) (j x b c f g : V.obj) : Prop where
  alg : Algebra V j x b
  led : Ledger V j x c f
  ext : ExtensionMap V b c f g

def cost (V : ZFCModel.{0}) (g a : V.obj) (m : N V) := idx V (V.app g a) m

variable (P : Data V j x b c f g)
include P

theorem Data.field (ha : V.mem a c) : V.mem a b :=
  (field_gen P.alg P.led.1).2.1 _ ha

theorem Data.open_event (ha : Opens V c a) : V.mem a b :=
  opens_event P.alg P.led.1 ha

theorem Data.sub (ha : V.mem a b) : V.sub a x :=
  (V.laws.power_spec _ _).mp (P.alg.2.1.1 _ ha)

theorem Data.cut (ha : V.mem a b) : Cut V.toSets (V.app g a) :=
  outer_cut P.led (P.ext.2 _ ha) (P.sub ha)

theorem Data.mono (ha : V.mem a b) (hd : V.mem d b) (s : V.sub a d) :
    V.sub (V.app g a) (V.app g d) := outer_mono (P.ext.2 _ ha) (P.ext.2 _ hd) s

theorem Data.cm (ha : V.mem a b) (hd : V.mem d b) (s : V.sub a d) (hm : 0 < M) :
    cost V g a M ≤ cost V g d M :=
  idx_mono (P.cut ha) (P.cut hd) hm (P.mono ha hd s)

theorem Data.empty : V.app g V.empty = V.empty :=
  (outer_extends P.alg.1 P.led ((P.led.1 _).mpr (local_empty V j x)) (P.ext.2 _ (event_empty P.alg))).trans
    (norm P.alg.1 P.led).1

theorem Data.null (hm : 0 < M) : cost V g V.empty M = 0 := by
  have h := P.cut (event_empty P.alg)
  unfold cost
  rw [P.empty] at h ⊢
  exact idx_zero V hm h

theorem Data.diff (ha : V.mem a b) (hd : V.mem d b) (s : Diff V.toSets a d t) :
    V.mem t b := P.alg.2.1.2.2.1 _ _ _ ha hd s

theorem Data.cup (ha : V.mem a b) (hd : V.mem d b) (s : UnionOf V.toSets a d t) :
    V.mem t b := by
  obtain ⟨u,um,un⟩ := event_cup P.alg ha hd
  exact V.laws.ext u t (fun z => (un z).trans (s z).symm) ▸ um

theorem Data.same (ha : V.mem a c) : V.app g a = V.app f a :=
  outer_extends P.alg.1 P.led ha (P.ext.2 _ (P.field ha))

end
end IU11121.ProductSpace

