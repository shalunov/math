import NativeProductCover1634

/-! If X embeds in the power of an infinite cardinal k, then its
internally k-small subsets embed in that same power. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

noncomputable section
variable {V : ZFCModel.{0}} {A B C k K L D X Y f : V.obj}

def represents (V : ZFCModel.{0}) (X f S z : V.obj) :=
  ∀ x, V.mem x X → (V.mem x S ↔ ∃ i, V.mem i (π₀ V z) ∧
    ∀ j, V.atPair (π₁ V z) i j ↔ V.mem j (V.ev f x))

theorem representsDP (V : ZFCModel.{0}) (X f : V.obj) : Bin V (represents V X f) := by
  unfold represents
  apply DP.every
  apply DP.imp
  · slots1634
  apply DP.iff
  · slots1634
  apply DP.some
  apply DP.both (DP.mem (DF.here _) (fieldDF V false (DF.here _).up.up))
  apply DP.every
  apply DP.iff
  · exact DP.atPair (fieldDF V true (DF.here _).up.up.up) (DF.here _).up (DF.here _)
  exact DP.mem (DF.here _) ((DF.const _ f).ev (DF.here _).up.up)

theorem small_sets (ik : V.InfiniteCard k) (u : V.AtMost X (V.power k))
    (l : ∀ s, V.mem s A → V.sub s X ∧ V.AtMost s k)
    (ip : V.InfiniteCard K) (p : V.AtMost (V.power k) K) : V.AtMost A K := by
  obtain ⟨f,m,j⟩ := u
  obtain ⟨T,t⟩ := V.cartesian k k
  obtain ⟨W,w⟩ := V.cartesian (V.power k) (V.power T)
  have low := product_low w ip p (IU16410.ZFCModel.trans (power_mono (square ik t)) p)
  apply IU16410.ZFCModel.trans _ low
  obtain ⟨r,q⟩ := V.defineRel A W _ (representsDP V X f)
  apply disjoint_codes q
  · intro s hs
    obtain ⟨sub,g,gm,gi⟩ := l _ hs
    obtain ⟨D,d,b⟩ := image_sub (F:=V.ev g) (fun v => (DF.const _ g).ev v) s k
      (fun _ e => ev_mem gm e)
    obtain ⟨H,a⟩ := V.defineSet T (fun y => ∃ x i j, V.mem x s ∧ V.atPair g x i ∧
        V.mem j (V.ev f x) ∧ y = V.ordered i j) (by
      apply DP.some
      apply DP.some
      apply DP.some
      apply DP.both
      · slots1634
      apply DP.both
      · slots1634
      exact (DP.mem (DF.here _) ((DF.const _ f).ev (DF.here _).up.up)).both
        (DP.eq (DF.input _).up.up.up ((DF.here _).up.ordered (DF.here _))))
    have dl : V.sub D k := by
      intro i hi
      obtain ⟨_,e,rfl⟩ := (d _).mp hi
      exact ev_mem gm e
    have row (x) (hx : V.mem x s) (y) :
        V.atPair H (V.ev g x) y ↔ V.mem y (V.ev f x) := by
      rw [ev_map gm hx]
      constructor
      · intro h
        obtain ⟨_,x',_,_,hx',gx,hy,e⟩ := (a _).mp h
        obtain ⟨i,rfl⟩ := ordered_inj (M:=V) e
        have eq := gi _ _ hx hx' (i.trans (map_at gm gx).symm)
        rwa [eq]
      · intro h
        have hy := (V.laws.power_spec _ _).mp (ev_mem m (sub _ hx)) _ h
        exact (a _).mpr ⟨(t _).mpr ⟨_,_,(gm.2 _ hx).1,hy,rfl⟩,x,_,_,hx,(gm.2 _ hx).2,h,rfl⟩
    refine ⟨_,(w _).mpr ⟨D,H,(V.laws.power_spec _ _).mpr dl,
      (V.laws.power_spec _ _).mpr (fun _ e => ((a _).mp e).1),rfl⟩,?_⟩
    intro x hx
    simp only [π₀_pair,π₁_pair]
    refine ⟨fun h => ⟨_,(d _).mpr ⟨_,h,rfl⟩,row x h⟩,?_⟩
    rintro ⟨i,hi,u⟩
    obtain ⟨y,hy,rfl⟩ := (d i).mp hi
    have e := V.laws.ext _ _ fun z => (u z).symm.trans (row _ hy z)
    rwa [ev_inj m j hx (sub _ hy) e]
  · intro s t z hs ht _ x y
    apply V.laws.ext
    intro i
    exact ⟨fun e => (y _ ((l _ hs).1 _ e)).mpr ((x _ ((l _ hs).1 _ e)).mp e),
           fun e => (x _ ((l _ ht).1 _ e)).mpr ((y _ ((l _ ht).1 _ e)).mp e)⟩

theorem small_universe (ik : V.InfiniteCard k) (ip : V.InfiniteCard K)
    (p : V.Equinum (V.power k) K) (u : V.AtMost X K) :
    ∃ S, (∀ t, V.mem t S ↔ V.sub t X ∧ V.AtMost t k) ∧ V.AtMost S K := by
  obtain ⟨S,d⟩ := V.defineSet (V.power X) (fun x => V.AtMost x k)
    (DP.bound (DF.input _) (DF.const _ k))
  have e (t) : V.mem t S ↔ V.sub t X ∧ V.AtMost t k := by rw [d,V.laws.power_spec]
  exact ⟨S,e,small_sets ik (IU16410.ZFCModel.trans u (sym_bound p))
    (fun _ => (e _).mp) ip (IU16410.small_of_equinum p)⟩

end
end IU1634.Native
