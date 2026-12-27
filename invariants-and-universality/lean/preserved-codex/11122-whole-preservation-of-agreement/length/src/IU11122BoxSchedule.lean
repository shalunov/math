import IU11122BoxBudgets

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

def ClockSlot (V : ZFCModel.{0}) (π n i : V.obj) :=
  ∃ j, V.mem j V.omega ∧ V.atPair π (V.ordered n j) i

theorem dClockSlot (V : ZFCModel.{0}) (π n i : Nat) :
    V.D (fun z => ClockSlot V (z π) (z n) (z i)) := by
  unfold ClockSlot
  repeat' first | apply D.some | apply D.both | apply liftatom | apply tIndex | apply tOrdered | apply tOmega

structure Schedule (V : ZFCModel.{0}) (W π : V.obj) : Prop where
  square : V.Product V.omega V.omega W
  slots : V.Map π W V.omega
  unique : V.InjOn π W

theorem make_schedule (V : ZFCModel.{0}) : ∃ W π, Schedule V W π := by
  obtain ⟨W,p⟩ := V.cartesian V.omega V.omega
  obtain ⟨π,m,i⟩ := V.omega_square p
  exact ⟨W,π,p,m,i⟩

variable {π : V.obj}

theorem Schedule.only (sch : Schedule V W π) (a : ClockSlot V π n i) (b : ClockSlot V π k i) :
    n=k := by
  obtain ⟨j,_,ej⟩ := a
  obtain ⟨s,_,es⟩ := b
  exact (ordered_inj (M:=V) (sch.unique _ _ (pair_domain sch.slots ej).1
    (pair_domain sch.slots es).1 ((map_at sch.slots ej).trans (map_at sch.slots es).symm))).1

theorem Schedule.assign (sch : Schedule V W π) (mn : V.mem n V.omega)
    (ct : V.AtMost T V.omega) :
    ∃ f, V.Map f T V.omega ∧ V.InjOn f T ∧ ∀ t, V.mem t T → ClockSlot V π n (V.app f t) := by
  obtain ⟨a,ma,inj⟩ := ct
  obtain ⟨r,rel⟩ := V.relate T V.omega (push a (push π (V.env n))) (fun z =>
    ∃ j h, V.atPair (z 2) (z 0) j ∧ h = V.ordered (z 4) j ∧ V.atPair (z 3) h (z 1))
    (by int16410)
  obtain ⟨f,mf,sel⟩ := select rel (by
    intro t mt
    obtain ⟨mj,edge⟩ := ma.2 t mt
    obtain ⟨mi,e⟩ := sch.slots.2 _ ((sch.square _).mpr ⟨_,_,mn,mj,rfl⟩)
    exact ⟨_,mi,_,_,edge,rfl,e⟩)
  have read (t) (mt : V.mem t T) : V.atPair π (V.ordered n (V.app a t)) (V.app f t) := by
    obtain ⟨j,h,edge,rfl,e⟩ := sel t mt
    change V.atPair a t j at edge
    rw [map_at ma edge]
    exact e
  refine ⟨f,mf,?_,fun t mt => ⟨_,(ma.2 t mt).1,read _ mt⟩⟩
  intro x y mx my eq
  have e := read x mx
  have h := read y my
  exact inj x y mx my (ordered_inj (M:=V) (sch.unique _ _ (pair_domain sch.slots e).1
    (pair_domain sch.slots h).1 ((map_at sch.slots e).trans (eq.trans (map_at sch.slots h).symm)))).2

theorem Schedule.bounded (sch : Schedule V W π) (mk : V.mem k V.omega) :
    ∃ b, V.mem b V.omega ∧ ∀ i n, V.mem i k → ClockSlot V π n i → V.mem n b := by
  have ind := V.induct (V.env π) (fun z => ∃ b, V.mem b V.omega ∧
    ∀ i n, V.mem i (z 0) → ClockSlot V (z 1) n i → V.mem n b) (by
      repeat' first | apply dClockSlot | apply D.some | apply D.both | apply D.every | apply D.imp | apply D.atom | apply liftatom | apply tIndex | apply tOmega)
  apply ind _ _ _ mk
  · exact ⟨_,V.laws.infinity.1.1,fun _ _ m => (V.laws.empty_spec _ m).elim⟩
  intro j _ ih
  obtain ⟨b,mb,le⟩ := ih
  by_cases yes : ∃ n, ClockSlot V π n j
  · obtain ⟨n,s⟩ := yes
    have mn : V.mem n V.omega := by
      obtain ⟨_,_,e⟩ := s
      obtain ⟨_,_,h,_,eq⟩ := (sch.square _).mp (pair_domain sch.slots e).1
      rw [(ordered_inj (M:=V) eq).1]
      exact h
    let a : N V := ⟨n,mn⟩
    let z : N V := ⟨b,mb⟩
    refine ⟨_,(z+(a+1)).num,?_⟩
    intro i t m h
    rcases (V.mem_succ _ _).mp m with mi|rfl
    · exact N.sub.mp (le_add_of_nonneg_right (N.nonneg (a+1)) : z ≤ _) _ (le i t mi h)
    rw [sch.only h s]
    exact N.lt.mp ((plus_incr a N.one_pos).trans_le (le_add_of_nonneg_left (N.nonneg z)))
  refine ⟨_,mb,?_⟩
  intro i t m h
  rcases (V.mem_succ _ _).mp m with mi|rfl
  · exact le i t mi h
  exact (yes ⟨_,h⟩).elim

end
end IU11122
