import LoomCircuitLift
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

def Outputs (V : ZFCModel.{0}) (A L K b g : V.obj) :=
  BorelMap V g ∧ ∀ t, V.mem t (C V) → ∀ i, V.mem i V.omega →
    (V.mem i (V.app g t) ↔ Lit V A L K t (V.app b i))

theorem outputs (w : Circuit V A L R f) (m : V.Map b V.omega A) (K : V.obj) :
    ∃ g, Outputs V A L K b g := by
  let a := push V.omega (push A (push L (push K (V.env b))))
  obtain ⟨_,h⟩ := V.relate (C V) (C V) a (fun s => ∀ i, V.mem i (s 2) →
    (V.mem i (s 1) ↔ ∃ x, V.atPair (s 6) i x ∧ Lit V (s 3) (s 4) (s 5) (s 0) x))
    (by repeat first | apply dLit | apply D.every | apply D.imp | apply D.iff | apply D.some | apply D.both | apply D.atom | apply D.atPair)
  change V.Rel (C V) (C V) _ (fun t y => ∀ i, V.mem i V.omega →
    (V.mem i y ↔ ∃ x, V.atPair b i x ∧ Lit V A L K t x)) at h
  obtain ⟨g,k,d⟩ := select h (fun t _ => by
    obtain ⟨y,u⟩ := V.cut V.omega (push t a) (fun s =>
      ∃ x, V.atPair (s 6) (s 0) x ∧ Lit V (s 3) (s 4) (s 5) (s 1) x)
      (by repeat first | apply dLit | apply D.atPair | apply D.both | apply D.some)
    exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ i => ((u _).mp i).1),
      fun _ i => (u _).trans (and_iff_right i)⟩)
  have e (t) (i : V.mem t (C V)) (n) (j : V.mem n V.omega) :
      V.mem n (V.app g t) ↔ Lit V A L K t (V.app b n) :=
    (d _ i _ j).trans ⟨fun ⟨_,v,l⟩ => (map_at m v).symm ▸ l,
      fun l => ⟨_,(m.2 _ j).2,l⟩⟩
  exact ⟨g,borel_map ⟨k,fun _ j => (borel_circuit w K (m.2 _ j).1).agree
    fun _ x => (e _ x _ j).symm⟩,e⟩

def Terminal (V : ZFCModel.{0}) (A L K b π d r X Y v n H u : V.obj) :=
  BorelC V H ∧ BorelMap V u ∧ ∃ g, Outputs V A L K b g ∧
    ∀ t, V.mem t (C V) →
      (V.mem t H ↔ OnTrace V π d r X Y n (SetOf V (V.app g t))) ∧
      ∀ i, V.mem i V.omega → (V.mem i (V.app u t) ↔ Scan V π v (SetOf V (V.app g t)) i)

theorem terminal (w : Circuit V A L R f) (m : V.Map b V.omega A) (a : V.mem d (C V))
    (K π r X Y v n : V.obj) : ∃ H u, Terminal V A L K b π d r X Y v n H u := by
  obtain ⟨l,j⟩ := outputs w m K
  obtain ⟨H,k,y⟩ := pull_event j.1 (event_trace π r X Y n a)
  obtain ⟨g,t,u⟩ := scanner V π v
  obtain ⟨s,z,e⟩ := compose j.1 (borel_map t)
  refine ⟨H,s,k,z,l,j,fun _ i => ⟨y _ i,?_⟩⟩
  rw [e _ i]
  exact u _ (j.1.1.2 _ i).1

end IU13B2.Dyadic.InternalTree.Loom
