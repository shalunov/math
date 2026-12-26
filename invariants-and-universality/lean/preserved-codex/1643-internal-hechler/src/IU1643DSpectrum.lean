import IU1643DPositive

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

/-- A rectangular instance with both Cartesian products recorded as
parameters. The products will be certified literally in each model. -/
structure Axes where
  R : V
  C : V
  B : V
  input : V
  square : V

def Rect (R C B : V) : Axes := ⟨R,C,B,R.prod C,B.prod B⟩

def Every (W : Option V) (p : V → Prop) : Prop :=
  match W with
  | none => ∀ x, p x
  | some w => ∀ x ∈ w, p x

def SomeIn (W : Option V) (p : V → Prop) : Prop :=
  match W with
  | none => ∃ x, p x
  | some w => ∃ x ∈ w, p x

/-- Bounded form of the exact graph predicate. -/
def BMap (X Y f : V) :=
  (∀ z ∈ f, ∃ x ∈ X, ∃ y ∈ Y, z = ZFSet.pair x y) ∧
  ∀ x ∈ X, ∃ y ∈ Y, ZFSet.pair x y ∈ f ∧ ∀ z ∈ Y, ZFSet.pair x z ∈ f → z = y

theorem bounded_map {X Y f : V} : BMap X Y f ↔ MapOn X Y f := by
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s,fun x hx => ?_⟩
    obtain ⟨y,_,a,u⟩ := h x hx
    refine ⟨y,a,fun z b => ?_⟩
    obtain ⟨w,_,v,hv,e⟩ := s _ b
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact u _ hv b
  · intro h
    refine ⟨h.1,fun x hx => ?_⟩
    obtain ⟨y,hy,e⟩ := read_map h hx
    exact ⟨y,hy,e,fun _ _ v => same_value h hx v e⟩

def Equation (s : Axes) (d T a b : V) :=
  ∀ x ∈ s.R, ∀ y ∈ s.C, ∀ u ∈ s.B, ∀ v ∈ s.B, ∀ z ∈ s.B,
    ZFSet.pair x u ∈ a → ZFSet.pair y v ∈ b → cell T x y z → cell d u v z

def ReadsAt (W : Option V) (s : Axes) (d T : V) :=
  SomeIn W fun a => SomeIn W fun b =>
    BMap s.R s.B a ∧ BMap s.C s.B b ∧ Equation s d T a b

def Single (W : Option V) (s : Axes) :=
  SomeIn W fun d => BMap s.square s.B d ∧
    Every W fun T => BMap s.input s.B T → ReadsAt W s d T

def Listing (W : Option V) (s : Axes) (J F : V) :=
  (∀ z ∈ F, ∃ j ∈ J, SomeIn W fun d => z = ZFSet.pair j d) ∧
  ∀ j ∈ J, SomeIn W fun d => ZFSet.pair j d ∈ F ∧ BMap s.square s.B d ∧
    Every W fun e => ZFSet.pair j e ∈ F → e = d

def CoversAt (W : Option V) (s : Axes) (J F : V) :=
  Listing W s J F ∧ Every W fun T => BMap s.input s.B T →
    ∃ j ∈ J, SomeIn W fun d => ZFSet.pair j d ∈ F ∧ ReadsAt W s d T

def Injection (Q J f : V) :=
  BMap Q J f ∧ ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ J,
    ZFSet.pair x z ∈ f → ZFSet.pair y z ∈ f → x = y

/-- Attainment with the indicated index set, and an injection of it
into the index set of every competing cover, inside the same universe. -/
def Minimum (W : Option V) (s : Axes) (Q : V) :=
  (SomeIn W fun F => CoversAt W s Q F) ∧
  Every W fun J => Every W fun F => CoversAt W s J F → SomeIn W (Injection Q J)

theorem single_of_host {W R C B : V} (h : Universal W R C B) :
    Single (some W) (Rect R C B) := by
  obtain ⟨d,hd,a,b⟩ := h
  refine ⟨d,hd,bounded_map.mpr a,?_⟩
  intro T hT m
  obtain ⟨l,hl,r,hr,u,v,e⟩ := b T hT (bounded_map.mp m)
  exact ⟨l,hl,r,hr,bounded_map.mpr u,bounded_map.mpr v,
    fun x hx y hy i _ j _ z _ => e x hx y hy i j z⟩

theorem host_of_single {W R C B : V} (h : Single (some W) (Rect R C B)) :
    Universal W R C B := by
  obtain ⟨d,hd,a,b⟩ := h
  refine ⟨d,hd,bounded_map.mp a,?_⟩
  intro T hT m
  obtain ⟨l,hl,r,hr,u,v,e⟩ := b T hT (bounded_map.mpr m)
  refine ⟨l,hl,r,hr,bounded_map.mp u,bounded_map.mp v,?_⟩
  intro x hx y hy i j z xi yj w
  obtain ⟨i',hi,r1⟩ := read_map (bounded_map.mp u) hx
  obtain ⟨j',hj,r2⟩ := read_map (bounded_map.mp v) hy
  obtain ⟨z',hz,r3⟩ := read_map m (ZFSet.pair_mem_prod.mpr ⟨hx,hy⟩)
  have ei := same_value (bounded_map.mp u) hx xi r1
  have ej := same_value (bounded_map.mp v) hy yj r2
  have ez := same_value m (ZFSet.pair_mem_prod.mpr ⟨hx,hy⟩) w r3
  subst i' j' z'
  exact e x hx y hy i hi j hj z hz xi yj w

end
end InvariantsUniversality.FixedMoving.Decoder
