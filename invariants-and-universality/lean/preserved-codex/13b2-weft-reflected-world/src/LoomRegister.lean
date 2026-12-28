import LoomComposition
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

def ReadCell (V : ZFCModel.{0}) (o c f P b i t : V.obj) :=
  ∃ z, V.atPair b i z ∧ V.mem z P ∧ Lookup V o c f z t

theorem cell_def (V : ZFCModel.{0}) (o c f P b i t : Nat) :
    V.D (fun h => ReadCell V (h o) (h c) (h f) (h P) (h b) (h i) (h t)) := by
  unfold ReadCell
  repeat first | apply lookup_def | apply D.atom | apply D.atPair | apply D.both | apply D.some

def Registers (V : ZFCModel.{0}) (f P b g : V.obj) :=
  BorelMap V g ∧ ∀ t, V.mem t (C V) → ∀ i, V.mem i V.omega →
    (V.mem i (V.app g t) ↔ V.mem (V.app b i) P ∧ Lookup V V.omega (C V) f (V.app b i) t)

theorem register (m : V.Map b V.omega A) (w : Openings V f P) :
    ∃ g, Registers V f P b g := by
  let a := push V.omega (push (C V) (push f (push P (V.env b))))
  obtain ⟨_,h⟩ := V.relate (C V) (C V) a (fun s => ∀ i, V.mem i (s 2) →
    (V.mem i (s 1) ↔ ReadCell V (s 2) (s 3) (s 4) (s 5) (s 6) i (s 0)))
    (by repeat first | apply cell_def | apply D.every | apply D.imp | apply D.iff | apply D.atom)
  change V.Rel (C V) (C V) _ (fun t y => ∀ i, V.mem i V.omega →
    (V.mem i y ↔ ReadCell V V.omega (C V) f P b i t)) at h
  obtain ⟨g,k,d⟩ := select h (fun t _ => by
    obtain ⟨y,u⟩ := V.cut V.omega (push t a) (fun s =>
      ReadCell V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) (by apply cell_def)
    exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ i => ((u _).mp i).1),
      fun _ i => (u _).trans (and_iff_right i)⟩)
  have e (t) (a₀ : V.mem t (C V)) (i) (i₀ : V.mem i V.omega) :
      V.mem i (V.app g t) ↔ V.mem (V.app b i) P ∧ Lookup V V.omega (C V) f (V.app b i) t := by
    rw [d _ a₀ _ i₀]
    constructor
    · rintro ⟨_,v,l⟩
      rw [map_at m v]
      exact l
    exact fun l => ⟨_,(m.2 _ i₀).2,l⟩
  refine ⟨g,borel_map ⟨k,?_⟩,e⟩
  intro i j
  by_cases p : V.mem (V.app b i) P
  · exact ((constant_event V _).both (w _ p)).agree fun _ x => (e _ x _ j).symm
  exact (constant_event V False).agree fun t x =>
    ⟨fun h => h.elim,fun h => p ((e _ x _ j).mp h).1⟩

theorem register_transport (m : V.Map b V.omega A) {f t g : E.obj}
    (z : Registers E f (e.j P) (e.j b) g) (l : E.mem t (C E)) (w : Decides V e P f t G) :
    Transport e (Stream V b G) (SetOf E (E.app g t)) := by
  refine ⟨fun _ i => i.1,?_⟩
  intro i
  have u (n) (j : V.mem n V.omega) : E.mem (e.j n) (E.app g t) ↔ V.app b n ∈ G := by
    rw [z.2 _ l _ ((digit e _).mpr ⟨_,j,rfl⟩),lift_app e m j,e.mem,w]
  constructor
  · intro a
    obtain ⟨n,k,rfl⟩ := (digit e _).mp ((E.laws.power_spec _ _).mp (z.1.1.2 _ l).1 _ a)
    exact ⟨_,⟨k,(u _ k).mp a⟩,rfl⟩
  rintro ⟨n,j,rfl⟩
  exact (u _ j.1).mpr j.2

end IU13B2.Dyadic.InternalTree.Loom
