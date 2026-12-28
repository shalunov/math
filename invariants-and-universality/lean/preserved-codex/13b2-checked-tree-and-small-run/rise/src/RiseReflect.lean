import RiseRecover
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

variable {φ₀ : Formula} (M : Presentation O) (h : Generic O G)

theorem reflected (k : DescribesRequest φ₀) (ops : Agency V φ₀ M.carrier M.edges a R A)
    (hit : Reading.Hits V M.carrier M.edges A G) (st : Stems V M.carrier A)
    (fn : ∀ r, V.mem r R → ∀ u v, V.atPair r a u → V.atPair r a v → u = v)
    (i : V.mem D₀ A) (allS : Sheet V a R A R U) (localS : Sheet V a R A D₀ Z)
    (largeS : Sheet V a R R D₀ Y) (W : Stock (extension M h))
    (ok : ∀ y, (extension M h).mem y (h.name Y) → Triple W y) :
    Echo (extension M h) (h.name U) (h.name Z) (h.name Y) := by
  let F := extension M h
  rintro s b t ⟨o,d⟩ bt l
  obtain ⟨r,u,_,⟨r₀,r₁,_,r₂,_⟩,_,eq⟩ := (points M h allS _).mp d
  obtain ⟨J,m⟩ := marked l
  obtain ⟨x,v,p,L,p₀,e⟩ := (points M h largeS _).mp m
  obtain ⟨B,K,y,f,w⟩ := st
  obtain ⟨_,j,c⟩ := old_stem (Cross.checkInclusion M h) y f
    (((triple_iff _ _ _ _).mp (ok _ m)).2.1)
  obtain ⟨z,n,z₀⟩ := w _ j
  have ce : h.name z = s := (check_eq M h z₀).symm.trans c
  have req : Request F (h.name u) (h.name v) (h.name z) :=
    ⟨_,_,_,_,_,eq,e,congrArg (fun a => F.ordered a J) ce.symm,bt⟩
  obtain ⟨_,v',_,g,g',b',_,t',_,K',m',u',k',sub⟩ :=
    recover M h k ops hit i r₁ r₂ (fun _ => fn _ r₀ _ _ r₂) n L p₀ req
  have bb := (ordered_inj (M := F) (eq.symm.trans m')).1
  have mem := (points M h localS _).mpr ⟨_,_,_,g,g',rfl⟩
  have v₁ := (points M h allS _).mpr
    ⟨_,_,_,⟨g.1,g.2.1,g.1,g.2.2.2⟩,g',rfl⟩
  rw [u'] at mem v₁
  exact ⟨t',⟨_,v₁⟩,bb.symm ▸ sub,_,K',k'.trans (congrArg (fun a => F.ordered a K') ce),mem⟩

end IU13B2.Dyadic.InternalTree.Rise
