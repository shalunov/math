import IU11121UnionBound
/-! Supports for actual events in an internal fair product. All uses of
countability in this file refer to injections in the membership model. -/
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {j x k i f a b r u y ν : V.obj}

def Controls (V : ZFCModel.{0}) (x e s : V.obj) : Prop :=
  ∀ r t, V.mem r x → V.mem t x →
    (∀ i y, V.mem i s → (V.atPair r i y ↔ V.atPair t i y)) →
    (V.mem r e ↔ V.mem t e)

def Supported (V : ZFCModel.{0}) (j x w e : V.obj) : Prop :=
  ∃ s, V.sub s j ∧ V.AtMost s w ∧ Controls V x e s

theorem dControls (V : ZFCModel.{0}) (x e s : Nat) :
    V.D (fun ι => Controls V (ι x) (ι e) (ι s)) := by
  unfold Controls
  int16410

theorem dSupported (V : ZFCModel.{0}) (j x w e : Nat) :
    V.D (fun ι => Supported V (ι j) (ι x) (ι w) (ι e)) := by
  unfold Supported
  apply D.some
  exact (D.sub V 0 (j+1)).both ((D.atMost V 0 (w+1)).both (dControls V (x+1) (e+1) 0))

theorem joint_support {I F B : V.obj} (hi : V.InfiniteCard k) (sub : V.sub I k)
    (m : V.Map F I B) (h : ∀ i, V.mem i I → Supported V j x k (V.app F i)) :
    ∃ t, V.sub t j ∧ V.AtMost t k ∧ ∀ i, V.mem i I → Controls V x (V.app F i) t := by
  obtain ⟨R,hr⟩ := V.relate I (V.power j) (push F (push k (V.env x)))
    (fun s => V.AtMost (s 1) (s 3) ∧ ∃ e, V.atPair (s 2) (s 0) e ∧ Controls V (s 4) e (s 1))
    (by exact (D.atMost V 1 6).both (D.some ((D.atPair V 6 1 0).both (dControls V 8 0 2))))
  obtain ⟨H,hH,sel⟩ := select hr (by
    intro i hi'
    obtain ⟨s,a,b,c⟩ := h _ hi'
    exact ⟨s,(V.laws.power_spec _ _).mpr a,b,_,(m.2 _ hi').2,c⟩)
  obtain ⟨t,u,v,w⟩ := union_bound (V := V) hi sub hH (fun i i' => (sel _ i').1)
  refine ⟨t,u,v,?_⟩
  intro i i' r y rx yx eq
  obtain ⟨_,e,ed,ce⟩ := sel _ i'
  have c : Controls V x e (V.app H i) := ce
  change V.atPair F i e at ed
  rw [map_at m ed]
  exact c r y rx yx (fun z q hz => eq z q (w i i' z hz))

theorem supports_sigma (s : Sigma V.toSets x b) {B : V.obj}
    (w : ∀ e, V.mem e B ↔ V.mem e b ∧ Supported V j x V.omega e) :
    Sigma V.toSets x B := by
  have hi : V.InfiniteCard V.omega := ⟨V.omega_card,.inl rfl⟩
  have sub (e) (he : V.mem e b) := (V.laws.power_spec x _).mp (s.1 _ he)
  refine ⟨fun e h => s.1 _ ((w _).mp h).1,?_,?_,?_⟩
  · have f (z) (hz : V.mem z V.empty) : False := V.laws.empty_spec z hz
    exact (w x).mpr ⟨s.2.1,V.empty,fun z h => (f z h).elim,
      sub_bound (M := V) (fun z h => (f z h).elim),fun _ _ a b _ => iff_of_true a b⟩
  · intro a d t ha hd diff
    obtain ⟨ma,A,aj,sa,ca⟩ := (w _).mp ha
    obtain ⟨md,B',bj,sb,cb⟩ := (w _).mp hd
    obtain ⟨u,uj,su,au,bu⟩ := double_bound (V := V) hi aj bj sa sb
    refine (w _).mpr ⟨s.2.2.1 _ _ _ ma md diff,u,uj,su,?_⟩
    intro r y rx yx eq
    rw [diff,diff]
    exact and_congr (ca _ _ rx yx (fun i q h => eq i q (au _ h)))
      (not_congr (cb _ _ rx yx (fun i q h => eq i q (bu _ h))))
  · intro f a m u
    have mf : V.Map f V.omega b := ⟨m.1,fun i n =>
      ⟨((w _).mp (m.2 i n).1).1,(m.2 i n).2⟩⟩
    obtain ⟨t,tj,st,h⟩ := joint_support (V := V) hi (fun _ h => h) mf
      (fun i n => ((w _).mp (m.2 i n).1).2)
    refine (w _).mpr ⟨s.2.2.2 _ _ mf u,t,tj,st,?_⟩
    intro r y rx yx eq
    rw [u,u]
    exact exists_congr fun i => and_congr_right fun n => h i n _ _ rx yx eq

theorem ground_support (fair : FairProduct V.toSets k j x b ν)
    (ha : V.mem a b) : Supported V j x V.omega a := by
  obtain ⟨B,c⟩ := V.cut b (push j (push x (V.env V.omega))) _ (dSupported V 1 2 3 0)
  have w (e) : V.mem e B ↔ V.mem e b ∧ Supported V j x V.omega e := c e
  have gen := fair.2.2.1
  apply ((w a).mp (gen.2.2 B (supports_sigma (V := V) gen.1 w) ?_ a ha)).2
  intro e he
  refine (w e).mpr ⟨gen.2.1 _ he,?_⟩
  obtain ⟨s,t,⟨sj,n,hn,g,hg,gi,_⟩,_,ct⟩ := he
  refine ⟨s,sj,ZFCModel.trans (M := V) ⟨g,hg,gi⟩ (sub_bound (V.omega_ord.1 _ hn)),?_⟩
  intro r y rx yx eq
  have same (i) (h : V.mem i s) : V.app r i = V.app y i := by
    have mr := (fair.2.1 r).mp rx
    have my := (fair.2.1 y).mp yx
    exact map_at mr ((eq i _ h).mpr (my.2 i (sj i h)).2)
  rw [ct,ct]
  exact ⟨fun t => ⟨yx,fun i h => (same _ h).symm.trans (t.2 i h)⟩,
    fun t => ⟨rx,fun i h => (same _ h).trans (t.2 i h)⟩⟩

end IU11121.Extension
