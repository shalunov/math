import RiseNames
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

variable (M : Presentation O) (h : Generic O G)

theorem points (m : Sheet V a R A D₀ N) (z : (extension M h).obj) :
    (extension M h).mem z (h.name N) ↔
    ∃ x v r, Located V a R A D₀ x v r ∧ r ∈ G ∧ h.name v = z := by
  refine (h.members z N).trans ?_
  constructor
  · rintro ⟨v,r,i,j,k⟩
    obtain ⟨_,t⟩ := (m _ _).mp j
    exact ⟨_,_,_,t,i,k⟩
  exact fun ⟨_,_,_,t,i,k⟩ => ⟨_,_,i,(m _ _).mpr ⟨_,t⟩,k⟩

theorem counted (c : Count V X) :
    ∃ B, Count (extension M h) B ∧ ∀ x, V.mem x X → (extension M h).mem (h.name x) B := by
  let e := Cross.checkInclusion M h
  let U := extension M h
  obtain ⟨j,m,i⟩ := c
  have k : Count U (e.j X) := by
    unfold Count
    rw [←e.natural]
    exact ⟨_,lift_map e m,lift_inj e m i⟩
  obtain ⟨v,r,b,d⟩ := evaluation_map M h X
  change U.Map v (e.j X) r at b
  obtain ⟨B,a⟩ := image_graph b
  obtain ⟨_,y,z⟩ := a k
  exact ⟨B,y,fun x t => (z _).mpr ⟨_,(e.mem _ _).mpr t,d x t⟩⟩

theorem family_in (a R : V.obj) (c : Count V A) :
    ∃ B, Count (extension M h) B ∧ ∀ D, V.mem D A →
       ∃ N, (extension M h).mem (h.name N) B ∧ Sheet V a R A D N := by
  obtain ⟨X,w,y⟩ := batch a R c
  obtain ⟨_,m,z⟩ := counted M h w
  refine ⟨_,m,?_⟩
  intro D t
  obtain ⟨_,d,l⟩ := y _ t
  exact ⟨_,z _ d,l⟩

theorem sub_sheet (k : Sheet V a R A D₀ N) (u : Sheet V a R A R U) :
    (extension M h).sub (h.name N) (h.name U) := by
  intro z w
  obtain ⟨x,v,r,⟨i,j,_,p,q⟩,b,f⟩ := (points M h k z).mp w
  exact (points M h u z).mpr ⟨_,_,_,⟨i,j,i,p,q⟩,b,f⟩

end IU13B2.Dyadic.InternalTree.Rise
