import IU11121RowsPairNames
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

def ColumnLink (V : ZFCModel.{0}) (C i w z : V.obj) :=
  ∃ u x a t, Forcing.Prefix V.toSets w i u ∧ V.atPair w i x ∧
    Checked V C w a ∧ OrderedNames V C a x t ∧ z = V.ordered t u

theorem linkD (V : ZFCModel.{0}) (C i w z : Nat) :
    V.D (fun s => ColumnLink V (s C) (s i) (s w) (s z)) := by
  unfold ColumnLink OrderedNames UnorderedNames
  repeat' first | apply prefixD | apply dChecked | apply D.atPair | apply D.atom |
    apply D.iff | apply D.orderedEq | apply D.equal | apply D.either | apply D.every |
    apply D.some | apply D.both

def TaggedColumn (V : ZFCModel.{0}) (C i D T : V.obj) :=
  (∀ z, V.mem z T → ∃ w, V.mem w D ∧ ColumnLink V C i w z) ∧
    ∀ w, V.mem w D → Dom V.toSets w i → ∃ z, V.mem z T ∧ ColumnLink V C i w z

theorem tagged_column (V : ZFCModel.{0}) (C i D : V.obj) :
    ∃ T, TaggedColumn V C i D T := by
  let R : GroundRelation V := fun e w z => ColumnLink V (e 0) (e 1) w z
  have dr : InternallyCodedRelation V R := fun e w z => linkD V (e 0) (e 1) w z
  obtain ⟨B,b⟩ := ground_internal_witness_bound (ground_transitive_cover V) dr
    (push C (V.env i)) D
  obtain ⟨T,t⟩ := V.cut B (push D (push C (V.env i)))
    (fun s => ∃ w, V.mem w (s 1) ∧ ColumnLink V (s 2) (s 3) w (s 0))
    (by apply ZFCModel.D.some;apply ZFCModel.D.both;apply ZFCModel.D.atom;apply linkD)
  refine ⟨T,fun _ m => ((t _).mp m).2,?_⟩
  rintro w mw ⟨x,wx⟩
  obtain ⟨u,pu⟩ := prefix_exists V w i
  obtain ⟨a,ca⟩ := labels_total V C w
  obtain ⟨v,eq⟩ := ordered_names V C a x
  obtain ⟨z,mz,h⟩ := b w mw ⟨_,u,x,a,v,pu,wx,ca,eq,rfl⟩
  exact ⟨z,(t _).mpr ⟨mz,w,mw,h⟩,h⟩

end
end IU11121.Spectra.FreshRows
