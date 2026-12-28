import NativeTrace1634

/-! Count pairwise conflicting signed words by their internally chosen
small traces. Each trace separates one word's two sets of literals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

noncomputable section
variable {V : ZFCModel.{0}} {Y X k K L N i S f : V.obj}

def Width (V : ZFCModel.{0}) (X Y L k : V.obj) :=
  ∀ i, V.mem i Y → ∃ A, (∀ x, V.mem x A ↔ V.mem x X ∧ V.atPair L i x) ∧ V.AtMost A k

structure Words (V : ZFCModel.{0}) (X Y L N k : V.obj) : Prop where
  pos : Width V X Y L k
  neg : Width V X Y N k
  disj : ∀ i, V.mem i Y → ∀ x, V.mem x X → V.atPair L i x → ¬V.atPair N i x
  meet : ∀ i j, V.mem i Y → V.mem j Y → i ≠ j →
    ∃ x, V.mem x X ∧ V.atPair L i x ∧ V.atPair N j x

def Clear (V : ZFCModel.{0}) (f X L N S i : V.obj) : Prop :=
  ∀ x y, V.mem x X → V.atPair L i x → V.mem y X → V.atPair N i y →
    traceSet V f S x ≠ traceSet V f S y

theorem clearDP (V : ZFCModel.{0}) (f X L N : V.obj) : Bin V (Clear V f X L N) := by
  unfold Clear Ne
  apply DP.every
  apply DP.every
  apply DP.imp
  · slots1634
  apply DP.imp
  · slots1634
  apply DP.imp
  · slots1634
  apply DP.imp
  · slots1634
  exact (DP.eq (traceDF f (DF.here _).up.up.up (DF.here _).up)
    (traceDF f (DF.here _).up.up.up (DF.here _))).neg

theorem clear_words (ik : V.InfiniteCard k) (iK : V.InfiniteCard K)
    (p : V.Equinum (V.power k) K) (w : Words V X Y L N k) (sz : V.AtMost S k)
    (ok : ∀ i, V.mem i Y → Clear V f X L N S i) : V.AtMost Y K := by
  obtain ⟨Z,eq,b⟩ := small_universe ik iK p
    (IU16410.ZFCModel.trans (power_mono sz) (IU16410.small_of_equinum p))
  obtain ⟨r,d⟩ := V.defineRel Y Z
    (fun i T => ∀ t, V.mem t T ↔ ∃ x, V.mem x X ∧ V.atPair L i x ∧ traceSet V f S x = t) (by
      apply DP.every
      apply DP.iff
      · slots1634
      apply DP.some
      apply DP.both
      · slots1634
      apply DP.both
      · slots1634
      exact DP.eq (traceDF f (DF.const _ S) (DF.here _)) (DF.here _).up)
  apply IU16410.ZFCModel.trans _ b
  apply disjoint_codes d
  · intro i hi
    obtain ⟨A,a,l⟩ := w.pos _ hi
    have m (x) : V.mem (traceSet V f S x) (V.power S) :=
      (V.laws.power_spec _ _).mpr fun _ h => ((trace_iff _ _ _ _ _).mp h).1
    obtain ⟨T,v,j⟩ := image_sub (F:=traceSet V f S)
      (fun i => traceDF f (DF.const _ S) i) A (V.power S) (fun _ _ => m _)
    have sub : V.sub T (V.power S) := by
      intro t ht
      obtain ⟨_,_,rfl⟩ := (v _).mp ht
      exact m _
    refine ⟨T,(eq _).mpr ⟨sub,IU16410.ZFCModel.trans j l⟩,?_⟩
    intro t
    simp only [v,a,and_assoc]
  · intro i j T hi hj _ gi gj
    by_contra ne
    obtain ⟨x,hx,u,n⟩ := w.meet _ _ hi hj ne
    obtain ⟨y,hy,p,e⟩ := (gj _).mp ((gi _).mpr ⟨x,hx,u,rfl⟩)
    exact ok j hj y x hy p hx n e

theorem word_bound_small (ik : V.InfiniteCard k) (iK : V.InfiniteCard K)
    (p : V.Equinum (V.power k) K) (w : Words V X Y L N k) (sz : V.AtMost X (V.power K)) :
    V.AtMost Y K := by
  obtain ⟨f,m,j⟩ := sz
  obtain ⟨Z,u,b⟩ := small_universe ik iK p (V.refl_bound K)
  obtain ⟨r,d⟩ := V.defineRel Z Y _ (clearDP V f X L N)
  apply cover_bound (r:=r) iK b
  · intro i hi
    obtain ⟨A,a,l⟩ := w.pos i hi
    obtain ⟨B,b,n⟩ := w.neg i hi
    obtain ⟨S,sub,k,h⟩ := separating_set ik m j
      (fun _ h => ((a _).mp h).1) (fun _ h => ((b _).mp h).1) l n
      (fun _ h q => w.disj i hi _ ((a _).mp h).1 ((a _).mp h).2 ((b _).mp q).2)
    have t := (u _).mpr ⟨sub,k⟩
    exact ⟨S,t,(d.2 _ _ t hi).mpr fun _ _ hx v hy g =>
      h _ _ ((a _).mpr ⟨hx,v⟩) ((b _).mpr ⟨hy,g⟩)⟩
  intro S hs C eq
  have sub : V.sub C Y := fun _ h => ((eq _).mp h).1
  have wc : Words V X C L N k :=
    ⟨fun _ h => w.pos _ (sub _ h),fun _ h => w.neg _ (sub _ h),
     fun _ h => w.disj _ (sub _ h),fun _ _ h u => w.meet _ _ (sub _ h) (sub _ u)⟩
  exact clear_words (f:=f) ik iK p wc ((u _).mp hs).2 fun _ h =>
    (d.2 _ _ hs (sub _ h)).mp ((eq _).mp h).2

end
end IU1634.Native
