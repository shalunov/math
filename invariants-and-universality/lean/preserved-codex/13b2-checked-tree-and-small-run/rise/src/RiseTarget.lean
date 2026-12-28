import TreeSuccessorMaster
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

def Mark (V : ZFCModel.{0}) (Z s a : V.obj) :=
  ∃ y K, y = V.ordered s K ∧ V.atPair Z a y

def Settles (V : ZFCModel.{0}) (S Z s a : V.obj) :=
  Mark V Z s a ∨ ∀ t, V.mem t S → V.sub a t → ¬ Mark V Z s t

def Task (V : ZFCModel.{0}) (S Z s D : V.obj) :=
  ∀ a, V.mem a D ↔ V.mem a S ∧ Settles V S Z s a

theorem task (V : ZFCModel.{0}) (S Z s : V.obj) :
    ∃ D, V.mem D (V.power S) ∧ Task V S Z s D := by
  obtain ⟨D,h⟩ := V.cut S (push S (push Z (V.env s)))
    (fun e => Settles V (e 1) (e 2) (e 3) (e 0)) (by unfold Settles Mark; int16410)
  exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ m => ((h _).mp m).1),h⟩

theorem task_dense (d : Task V S Z s D₀) : DenseIn V S D₀ := by
  refine ⟨fun _ n => ((d _).mp n).1,?_⟩
  intro p m
  by_cases h : ∃ t, V.mem t S ∧ V.sub p t ∧ Mark V Z s t
  · obtain ⟨_,a,b,c⟩ := h
    exact ⟨_,(d _).mpr ⟨a,.inl c⟩,b⟩
  exact ⟨_,(d _).mpr ⟨m,.inr fun t i j k => h ⟨t,i,j,k⟩⟩,fun _ n => n⟩

theorem tasks (S : V.obj) (j : Count V B) (k : Count V T) :
    ∃ H, Count V H ∧ ∀ Z s, V.mem Z B → V.mem s T → ∃ D, V.mem D H ∧ Task V S Z s D := by
  obtain ⟨X,i⟩ := V.cartesian B T
  obtain ⟨_,r⟩ := V.relate X (V.power S) (V.env S)
    (fun e => ∃ Z s, e 0 = V.ordered Z s ∧ Task V (e 2) Z s (e 1))
    (by unfold Task Settles Mark; int16410)
  obtain ⟨w,m,u⟩ := select r (by
    intro x t
    obtain ⟨Z,s,_,_,rfl⟩ := (i _).mp t
    obtain ⟨D,d,a⟩ := task V S Z s
    exact ⟨_,d,_,_,rfl,a⟩)
  obtain ⟨H,b⟩ := image_graph m
  obtain ⟨_,e,g⟩ := b (count_product i j k)
  refine ⟨H,e,?_⟩
  intro Z s z l
  have a := (i _).mpr ⟨Z,s,z,l,rfl⟩
  obtain ⟨_,_,f,h⟩ := u _ a
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) f
  exact ⟨_,(g _).mpr ⟨_,a,rfl⟩,h⟩

end IU13B2.Dyadic.InternalTree.Rise
