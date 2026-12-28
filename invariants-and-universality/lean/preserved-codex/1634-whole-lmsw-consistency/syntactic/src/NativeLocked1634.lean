import NativeOrders1634

/-! The two tiers of the locked preparation, including coherence and
unchanged old pairwise intersections. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace IU1634.Native
open IU16410 IU16410.ZFCModel IU11121.Forcing
variable (V : ZFCModel.{0}) (T B k : V.obj)

def Tier (d r : V.obj) : Prop :=
  V.sub d T ∧ small V k d ∧
  (∀ t, V.mem t r → ∃ i j, V.mem i d ∧ V.mem j B ∧ t = V.ordered i j) ∧
  ∀ i, V.mem i d → ∃ z, V.sub z B ∧ small V k z ∧
    ∀ y, V.mem y B → (V.mem y z ↔ V.atPair r i y)

def Row (p : V.obj) : Prop := ∃ d r, p = V.ordered d r ∧ Tier V T B k d r

def preserve (d r e s : V.obj) : Prop :=
  V.sub e d ∧ V.sub s r ∧ ∀ i j, V.mem i e → V.mem j e → i ≠ j →
    ∀ y, V.mem y B → ((V.atPair r i y ∧ V.atPair r j y) ↔ (V.atPair s i y ∧ V.atPair s j y))

def locks (p q : V.obj) : Prop :=
  ∃ d r e s, p = V.ordered d r ∧ q = V.ordered e s ∧ preserve V B d r e s

def rows : Poset V where
  valid := Row V T B k
  below := locks V B
  refl := by
    rintro p ⟨d,r,rfl,_⟩
    exact ⟨_,_,_,_,rfl,rfl,fun _ h => h,fun _ h => h,fun _ _ _ _ _ _ _ => Iff.rfl⟩
  trans := by
    rintro p q u _ _ _ ⟨d,r,e,s,rfl,rfl,h,i,j⟩ ⟨_,_,f,t,eq,rfl,x,y,z⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    exact ⟨_,_,_,_,rfl,rfl,fun a g => h a (x a g),fun a g => i a (y a g),
      fun a b ha hb n w hw => (j _ _ (x a ha) (x b hb) n w hw).trans (z _ _ ha hb n w hw)⟩

def coherent (p : V.obj) : Prop :=
  ∃ a b d r e s, p = V.ordered a b ∧ a = V.ordered d r ∧ b = V.ordered e s ∧ V.sub s r

def locked : Poset V :=
  let P := pairOrder V (rows V T B B) (rows V T B k)
  { valid := fun p => P.valid p ∧ coherent V p
    below := P.below
    refl := fun p h => P.refl p h.1
    trans := fun a b c => P.trans a.1 b.1 c.1 }

theorem row_coded : Coded V (rows V T B k) := by
  obtain ⟨W,w⟩ := V.cartesian T B
  obtain ⟨U,u⟩ := V.cartesian (V.power T) (V.power W)
  have test : DP (singleC V) (Row V T B k) := by
    unfold Row Tier
    apply DP.some
    apply DP.some
    apply DP.both
    · slots1634
    apply DP.both
    · exact DP.sub (DF.here _).up (DF.const _ T)
    apply DP.both
    · exact small_def (DF.const _ k) (DF.here _).up
    apply DP.both
    · slots1634
    apply DP.every
    apply DP.imp
    · slots1634
    apply DP.some
    apply DP.both
    · exact DP.sub (DF.here _) (DF.const _ B)
    apply DP.both
    · exact small_def (DF.const _ k) (DF.here _)
    slots1634
  obtain ⟨A,a⟩ := V.defineSet U (Row V T B k) test
  obtain ⟨L,l⟩ := V.defineRel A A (locks V B) (by
    unfold locks preserve Sets.sub Ne
    slots1634)
  refine ⟨A,L,fun p => ⟨fun h => ((a p).mp h).2,fun h => ?_⟩,l⟩
  apply (a p).mpr
  refine ⟨(u p).mpr ?_,h⟩
  obtain ⟨d,r,rfl,h,_,x,_⟩ := h
  refine ⟨d,r,(V.laws.power_spec _ _).mpr h,(V.laws.power_spec _ _).mpr ?_,rfl⟩
  intro t ht
  obtain ⟨i,j,hi,hj,e⟩ := x _ ht
  exact (w t).mpr ⟨i,j,h _ hi,hj,e⟩

theorem restricted {P : Poset V} (h : Coded V P) {Q : Poset V} (R : V.obj → Prop)
    (test : DP (singleC V) R) (valid : ∀ x, Q.valid x ↔ P.valid x ∧ R x)
    (le : ∀ x y, Q.below x y ↔ P.below x y) : Coded V Q := by
  obtain ⟨A,L,a,l⟩ := h
  obtain ⟨S,s⟩ := V.defineSet A R test
  obtain ⟨D,d⟩ := V.defineRel S S (V.atPair L) (by slots1634)
  refine ⟨S,D,fun x => (s x).trans ((and_congr_left' (a x)).trans (valid x).symm),d.1,?_⟩
  intro x y hx hy
  exact (d.2 _ _ hx hy).trans ((l.2 _ _ ((s x).mp hx).1 ((s y).mp hy).1).trans (le x y).symm)

theorem lock_coded : Coded V (locked V T B k) :=
  restricted V (pair_coded (row_coded V T B B) (row_coded V T B k)) (coherent V)
    (by unfold coherent Sets.sub; slots1634) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)

def blank := V.ordered V.empty V.empty
def base := V.ordered (blank V) (blank V)

theorem row_blank (h : V.mem V.empty k) : (rows V T B k).valid (blank V) :=
  ⟨_,_,rfl,fun _ z => (V.laws.empty_spec _ z).elim,zero_small h,
    fun _ z => (V.laws.empty_spec _ z).elim,fun _ z => (V.laws.empty_spec _ z).elim⟩

theorem lock_base (h : V.mem V.empty k) (b : V.mem V.empty B) :
    (locked V T B k).valid (base V) :=
  ⟨pair_valid.mpr ⟨row_blank V T B B b,row_blank V T B k h⟩,
    _,_,_,_,_,_,rfl,rfl,rfl,fun _ z => z⟩

end IU1634.Native
