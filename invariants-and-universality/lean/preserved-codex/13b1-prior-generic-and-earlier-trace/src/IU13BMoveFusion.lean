import IU13BMoveProjection

namespace IU13B1.Motion
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}

open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}

variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}

variable {A₀ : Stock V} {w m h i c e C' a' p' q' : V.obj} {yes : Bool} {θ : Formula}


theorem rows_close (d : Cuts V T) (r₀ : FirstTrace.Roster V T X P) (j : V.mem f T)
    (m₀ : V.Map f V.omega P) (l : ∀ n, V.mem n V.omega →
      V.sub (V.app f n) (V.app f (V.succ n))) :
    ∃ a, V.mem a P ∧ ∀ n, V.mem n V.omega → V.sub (V.app f n) a := by
  have c : Desc V f :=
    ⟨⟨m₀.1,fun _ b => ⟨r₀.sub _ (m₀.2 _ b).1,(m₀.2 _ b).2⟩⟩,l⟩
  obtain ⟨a,y⟩ := master_exists c
  obtain ⟨H,h,e⟩ := d.rangeSet r₀.order j
  have eq : a = V.sUnion H := by
    apply V.laws.ext
    intro i
    rw [y.union,V.laws.union_spec]
    constructor
    · rintro ⟨n,b,g⟩
      exact ⟨_,(e _).mpr ⟨(m₀.2 _ b).1,n,b,(m₀.2 _ b).2⟩,g⟩
    rintro ⟨p,u,v⟩
    obtain ⟨_,n,b,g⟩ := (e p).mp u
    exact ⟨n,b,(map_at m₀ g).symm ▸ v⟩
  obtain ⟨A,smallA,domain⟩ := d.domains j m₀ (fun i b =>
    ((r₀.entries _).mp (m₀.2 i b).1).2.2.2.1)
  refine ⟨a,(r₀.entries a).mpr ⟨eq.symm ▸ r₀.model.join h,?_,y.valid.2.1,⟨A,smallA,?_⟩,
    fun _ b => y.valid.2.2.2 _ ((r₀.points _).mp b).2⟩,fun _ b => (y.lower _ b).2.2⟩
  · intro i hi
    obtain ⟨n,b,k⟩ := (y.union _).mp hi
    exact ((r₀.entries _).mp (m₀.2 _ b).1).2.1 _ k
  intro x
  rw [domain]
  constructor
  · rintro ⟨n,b,z,k⟩
    exact ⟨z,(y.union _).mpr ⟨n,b,k⟩⟩
  rintro ⟨z,k⟩
  obtain ⟨n,b,g⟩ := (y.union _).mp k
  exact ⟨n,b,z,g⟩

end IU13B1.Motion
