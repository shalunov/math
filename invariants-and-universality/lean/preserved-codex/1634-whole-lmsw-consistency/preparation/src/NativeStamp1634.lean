import NativeSprout1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

variable {G : Set V.obj} {o F i x j y : V.obj}

def Along (V : ZFCModel.{0}) (R S i x B : V.obj) :=
  ∃ z, V.mem z V.omegaTwo ∧ ¬V.mem z B ∧ V.atPair S z x ∧ V.atPair R i z

def Slot (V : ZFCModel.{0}) (S x : V.obj) :=
  ∃ f, V.Map f V.omegaTwo V.omegaTwo ∧ V.InjOn f V.omegaTwo ∧
    ∀ y, V.mem y V.omegaTwo → V.atPair S (V.app f y) x

theorem slots (V : ZFCModel.{0}) : ∃ S,
    (∀ z x y, V.atPair S z x → V.atPair S z y → x = y) ∧
    ∀ x, V.mem x V.omegaTwo → Slot V S x := by
  obtain ⟨Y,w⟩ := V.cartesian V.omegaTwo V.omegaTwo
  obtain ⟨F,m,j⟩ := square (inf_two V) w
  obtain ⟨S,s⟩ := V.defineRel V.omegaTwo V.omegaTwo
    (fun z x => ∃ y, V.mem y V.omegaTwo ∧ V.atPair F (V.ordered x y) z) (by slots1634)
  have get {z x} (h : V.atPair S z x) :
      ∃ y, V.mem (V.ordered x y) Y ∧ V.app F (V.ordered x y) = z := by
    obtain ⟨_,_,u,v,e⟩ := s.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    obtain ⟨y,h,e⟩ := (s.2 _ _ u v).mp h
    exact ⟨_,(w _).mpr ⟨_,_,v,h,rfl⟩,map_at m e⟩
  refine ⟨S,?_,?_⟩
  · intro z x y a b
    obtain ⟨_,l,t⟩ := get a
    obtain ⟨_,f,g⟩ := get b
    exact (ordered_inj (M:=V) (j _ _ l f (t.trans g.symm))).1
  intro x hx
  have xy {y} (h : V.mem y V.omegaTwo) := (w (V.ordered x y)).mpr ⟨_,_,hx,h,rfl⟩
  obtain ⟨f,u,t⟩ := V.func V.omegaTwo V.omegaTwo (fun y => V.ev F (V.ordered x y))
    ((DF.const _ _).ev ((DF.const _ _).ordered (DF.input _))) (fun _ h => ev_mem m (xy h))
  have d {y} (h : V.mem y V.omegaTwo) : V.app f y = V.app F (V.ordered x y) := by
    rw [←ev_map u h,t _ h,ev_map m (xy h)]
  refine ⟨f,u,?_,?_⟩
  · intro i k hi hk e
    rw [d hi,d hk] at e
    exact (ordered_inj (M:=V) (j _ _ (xy hi) (xy hk) e)).2
  exact fun _ h => (s.2 _ _ (u.2 _ h).1 hx).mpr ⟨_,h,by rw [d h]; exact (m.2 _ (xy h)).2⟩

def Occurs (V : ZFCModel.{0}) (G : Set V.obj) (i z : V.obj) :=
  ∃ p ∈ G, V.atPair (band V p) i z

theorem stamp_high (g : Generic (block v) G) (hi : V.mem i v.c)
    (s : Slot V A x) (b : V.mem B V.omegaTwo) :
    ∃ z, V.mem z V.omegaTwo ∧ ¬ V.mem z B ∧ V.atPair A z x ∧ Occurs V G i z := by
  obtain ⟨f,m,j,c⟩ := s
  let R := fun p => ∃ z, V.mem z V.omegaTwo ∧ ¬V.mem z B ∧ V.atPair A z x ∧ V.atPair (band V p) i z
  have d : DP (singleC V) R := by
    apply DP.some
    apply DP.both
    · slots1634
    apply DP.both
    · slots1634
    apply DP.both
    · slots1634
    exact DP.atPair (fieldDF V true (fieldDF V true (DF.input _).up)) (DF.const _ _) (DF.here _)
  obtain ⟨p,hp,u|n⟩ := ground_decides (lock_coded _ _ _ _) g d
  · obtain ⟨z,h,t,a,v⟩ := u
    exact ⟨_,h,t,a,_,hp,v⟩
  obtain ⟨q,l,y,e,k,r⟩ := escape_slot (g.valid _ hp) hi b m j
  exact (n q l ⟨_,(m.2 _ e).1,k,c _ e,r⟩).elim
end Lock
end
end IU1634.Native
