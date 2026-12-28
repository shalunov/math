import TreeMasks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension Cross StemCode
namespace Reading
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}
variable {π τ ρ₀ δ₀ γ₀ : V.obj}

variable {Z : V.obj} {I : Set V.obj}

theorem masks (k : Grid V π) (m : V.Map b V.omega A) (P L a : V.obj) :
    ∃ X Y Z, Masks V P L a b π X Y Z := by
  obtain ⟨X,x⟩ := V.cut V.omega (push b (V.env P))
    (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ V.mem y (s 2)) (by int16410)
  obtain ⟨Y,y,h⟩ := mask_rel k m L V.atPair (D.atPair V)
  obtain ⟨Z,z,f⟩ := mask_rel k m a (Short V) (by intros; unfold Short Bank13B2.Prefix; int16410)
  refine ⟨X,Y,Z,⟨(V.laws.power_spec _ _).mpr (fun _ m => ((x _).mp m).1),y,z⟩,?_,h,f⟩
  intro i e
  constructor
  · intro r
    obtain ⟨_,w,k,t⟩ := (x i).mp r
    change V.atPair b i w at k
    exact (map_at m k).symm ▸ (show V.mem w P from t)
  exact fun t => (x i).mpr ⟨e,_,(m.2 _ e).2,t⟩

def Pass (V : ZFCModel.{0}) (π d r X Y : V.obj) (I : Set V.obj) :=
  (∀ i ∈ I, V.mem i V.omega ∧ V.mem i X) ∧ I.Nonempty ∧
  (∀ i ∈ I, ∀ j, V.mem j V.omega → V.mem j X → Bit V π Y i j → j ∈ I) ∧
  (∀ i ∈ I, ∀ j ∈ I, ∃ k ∈ I, Bit V π Y k i ∧ Bit V π Y k j) ∧
  Accept V π d r I

def Shorter (V : ZFCModel.{0}) (π X Z : V.obj) (I : Set V.obj) : Set V.obj :=
  {i | V.mem i V.omega ∧ V.mem i X ∧ ∀ j, V.mem j V.omega → Bit V π Z i j → j ∈ I}

def Listed (V : ZFCModel.{0}) (A P a : V.obj) (G : Set V.obj) :=
  {p | V.mem p A ∧ V.mem p P ∧ ∀ q, Short V a p q → q ∈ G}

theorem shorter (m : V.Map b V.omega A) (o : V.Onto b V.omega A)
    (t : Masks V P L a b π X Y Z) (c : ClosedPrefixes V A) (e : V.sub a A) :
    Shorter V π X Z (Stream V b G) = Stream V b (Listed V A P a G) := by
  ext i
  constructor
  · rintro ⟨u,w,f⟩
    refine ⟨u,(m.2 _ u).1,(t.carrier _ u).mp w,?_⟩
    rintro q ⟨x,z,d⟩
    obtain ⟨j,v,rfl⟩ := o q (c _ _ _ (m.2 _ u).1 (e _ z) d)
    exact (f _ v ((t.prior _ _ u v).mpr ⟨_,z,d⟩)).2
  rintro ⟨u,_,w,f⟩
  exact ⟨u,(t.carrier _ u).mpr w,fun j v k => ⟨v,f _ ((t.prior _ _ u v).mp k)⟩⟩
end Reading

end IU13B2.Dyadic.InternalTree
