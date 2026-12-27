import IU11121LexOrder
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

def LowerBits (V : ZFCModel.{0}) (x r a : V.obj) :=
  ∀ z, V.mem z a ↔ V.mem z x ∧ LexBit V z r

theorem omega_init (hn : V.mem n V.omega) : FiniteSubset V.toSets n V.omega :=
  ⟨V.omega_ord.1 _ hn,finite_num V hn⟩

theorem first_event (alg : Algebra V V.omega x b) (r : V.obj) (hn : V.mem n V.omega) :
    ∃ a, V.mem a b ∧ ∀ z, V.mem z a ↔ V.mem z x ∧ FirstBit V z r n := by
  obtain ⟨a,ha⟩ := V.cut x (push r (V.env n)) (fun w => FirstBit V (w 0) (w 1) (w 2))
    (by unfold FirstBit; treeCode V)
  have read (z) : V.mem z a ↔ V.mem z x ∧ FirstBit V z r n := ha z
  refine ⟨a,local_event alg ⟨fun _ h => ((read _).mp h).1,_,omega_init (V.laws.infinity.1.2 _ hn),?_⟩,read⟩
  intro u v hu hv eq
  rw [read,read,and_iff_right hu,and_iff_right hv]
  exact ⟨fun h => close_left h (fun z hz y => eq z y hz),fun h => close_left h (fun z hz y => (eq _ y hz).symm)⟩

theorem lower_bits (alg : Algebra V V.omega x b) (r : V.obj) :
    ∃ a, V.mem a b ∧ LowerBits V x r a := by
  obtain ⟨T,hT⟩ := V.relate V.omega b (push x (V.env r))
    (fun z => ∀ t, V.mem t (z 1) ↔ V.mem t (z 2) ∧ FirstBit V t (z 3) (z 0))
    (by unfold FirstBit; treeCode V)
  obtain ⟨p,mp,hp⟩ := select hT (fun n hn => first_event alg r hn)
  obtain ⟨a,ha,ua⟩ := union_event (V := V) alg.2.1 mp
  refine ⟨a,ha,fun z => (ua z).trans ?_⟩
  constructor
  · rintro ⟨n,hn,m⟩
    obtain ⟨zx,e⟩ := (hp _ hn z).mp m
    exact ⟨zx,n,hn,e⟩
  · rintro ⟨zx,n,hn,e⟩
    exact ⟨n,hn,(hp _ hn z).mpr ⟨zx,e⟩⟩

def Ranks (V : ZFCModel.{0}) (x b g l : V.obj) :=
  (∃ y, V.Map l x y) ∧ ∀ r, V.mem r x →
    ∃ a, V.mem a b ∧ LowerBits V x r a ∧ V.app l r = V.app g a

variable (P : Data V V.omega x b c f g)
include P

theorem Data.rank_map : ∃ l, Ranks V x b g l := by
  obtain ⟨y,mg⟩ := P.ext.1
  obtain ⟨T,hT⟩ := V.relate x y (push b (push x (V.env g)))
    (fun z => ∃ a, V.mem a (z 2) ∧ LowerBits V (z 3) (z 0) a ∧ V.atPair (z 4) a (z 1))
    (by unfold LowerBits LexBit FirstBit; treeCode V)
  obtain ⟨l,ml,e⟩ := select hT (by
    intro r hr
    obtain ⟨a,ha,la⟩ := lower_bits P.alg r
    exact ⟨_,(mg.2 _ ha).1,a,ha,la,(mg.2 _ ha).2⟩)
  refine ⟨l,⟨_,ml⟩,fun r hr => ?_⟩
  obtain ⟨a,ha,la,p⟩ := e _ hr
  exact ⟨a,ha,la,(map_at mg p).symm⟩

omit P in
theorem patterns_bound (n : N V) (sp : Space V n.val y) : n ≤ number V y := by
  have fn := n.finite
  rw [← number_val n]
  apply (number_le fn (finite_space fn sp)).mp
  obtain ⟨T,hT⟩ := V.relate n.val y (push n.val (push V.one (V.env V.empty)))
    (fun z => ∀ m, V.mem m (z 2) → (m = z 0 → V.atPair (z 1) m (z 3)) ∧
      (m ≠ z 0 → V.atPair (z 1) m (z 4))) (by sets16410)
  apply disjoint_codes hT
  · intro z hz
    obtain ⟨S,hS⟩ := V.relate n.val V.two (push z (push V.one (V.env V.empty)))
      (fun s => (s 0 = s 2 → s 1 = s 3) ∧ (s 0 ≠ s 2 → s 1 = s 4)) (by sets16410)
    obtain ⟨a,ma,v⟩ := select hS (by
      intro m _
      by_cases eq : m = z
      · exact ⟨_,(Forcing.two_iff V.laws _).mpr (.inr rfl),fun _ => rfl,fun h => (h eq).elim⟩
      exact ⟨_,(Forcing.two_iff V.laws _).mpr (.inl rfl),fun h => (eq h).elim,fun _ => rfl⟩)
    refine ⟨a,(sp _).mpr ma,fun i hi => ⟨?_,?_⟩⟩
    · intro e
      have eq : V.app a i = V.one := (v _ hi).1 e
      exact eq ▸ (ma.2 _ hi).2
    intro e
    have eq : V.app a i = V.empty := (v _ hi).2 e
    exact eq ▸ (ma.2 _ hi).2
  intro a d w ha _ hw l r
  by_contra no
  have mw := (sp w).mp hw
  exact Forcing.one_ne V.laws ((map_at mw ((l a ha).1 rfl)).symm.trans (map_at mw ((r a ha).2 no)))

theorem Data.prefix_cell (hr : V.mem r x) (hm : 0 < M) :
    ∃ a, V.mem a b ∧ cost V g a M = 0 ∧
      ∀ z, V.mem z a ↔ V.mem z x ∧ SameBelow V r z M.val := by
  have fn := omega_init M.num
  have mr := (P.alg.1 _).mp hr
  obtain ⟨l,ml,eq⟩ := restrict_map (V := V) mr fn.1
  obtain ⟨a,ha,cy,_⟩ := cylinder P.alg fn ml
  obtain ⟨y,sy⟩ := V.map_space M.val V.two
  obtain ⟨hc,wt,_⟩ := cylinder_value P.alg.1 P.led fn ml cy sy
  rw [← P.same hc] at wt
  refine ⟨a,ha,?_,fun z => (cy z).trans (and_congr_right fun hz => ?_)⟩
  · unfold cost
    rcases below_grid (P.cut ha) hm with h|h
    · exact h
    have pos := frac_pos_left ((wt _).mp h).1
    have lt := (frac_lt hm (space_pos fn.2 sy)).mp ((wt _).mp h).2
    rw [one_mul] at lt
    exact (lt.not_ge ((patterns_bound M sy).trans (by
      simpa using mul_le_mul_of_nonneg_right (ge_one pos) (N.nonneg (number V y))))).elim
  rw [eq_below (V := V) mr ((P.alg.1 _).mp hz) M.num]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [eq i hi,eq_comm]

end
end IU11121.ProductSpace
