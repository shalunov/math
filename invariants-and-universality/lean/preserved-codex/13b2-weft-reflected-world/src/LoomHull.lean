import LoomRecognize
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

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}

def Reconstruct (sys : System V P L T D₀ φ ψ) (M : Presentation (internalOrder sys.iter.orderOn))
    (ζ : Formula) (π k Γ A b π₀ τ d r v X Y n p q : V.obj) :=
  ∀ {G} (g : Generic (internalOrder sys.iter.orderOn) G),
    let E := extension M g
    let e := checkInclusion M g
    ∃ t : V.obj → E.obj,
      (∀ a, V.mem a V.omegaTwo → ∃ Q R, ∃ s : Cross.Stage V P L T D₀ Q R a,
        ∃ N X Y S u, Mounted s N X Y S ∧ Obtained s M g k u (t a)) ∧
      let hit := AcceptsTuple V e ζ π Γ P A b π₀ d r X Y n t
      (q ∈ G → ∃ I, hit I) ∧
      (∀ I, hit I ↔ I = Trace V A G ∧ p ∈ G ∧ Hits V P L A G) ∧
      ∀ I, hit I → ∀ i, V.mem i V.omega → (E.mem (e.j i) (g.name τ) ↔ Scan V π₀ v (Stream V b I) i)

theorem full_hull [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) :
    ∃ π B k Γ θ ζ, Grid V π ∧ Numbering V B k ∧ Encodes θ Printed ∧ Encodes ζ Rise.Light ∧
      Workbook V φ θ P L π k Γ ∧
    ∀ S τ, Count V S → ∀ forms (params : List V.obj),
    ∃ α χ H A U f b π₀ d r v X Y Z, Universe V α χ H ∧
      Setup M H A U f S b π₀ τ d r v X Y Z forms ∧ Rise.Ready V P L A ∧ BitGuard V ζ P L Γ A ∧
      (∀ x ∈ params, V.mem x A) ∧
    ∀ p, V.mem p P → V.mem p A →
      ∃ q n, Serves M A b π₀ τ d r v X Y p q ∧ V.mem n V.omega ∧ V.app b n = p ∧
        Reconstruct sys M ζ π k Γ A b π₀ τ d r v X Y n p q := by
  obtain ⟨π,B,k,Γ,θ,ζ,y,z,c,l,h,o⟩ := precompute sys
  refine ⟨π,B,k,Γ,θ,ζ,y,z,c,l,h,?_⟩
  intro S τ s forms params
  obtain ⟨_,_,_,A,_,_,_,_,_,_,_,_,_,_,a,u,m,d,t⟩ := guarded_setup sys M ζ Γ S τ s forms params
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,u,m,d,t,?_⟩
  intro p p₀ p₁
  obtain ⟨q,r,w⟩ := Rise.master sys m p₀ p₁
  have a' := (master_graph sys.iter.orderOn M).mpr w
  have b' : Refines (internalOrder sys.iter.orderOn) q p := ⟨w.1,p₀,r⟩
  obtain ⟨n,n₀,p₂⟩ := u.read.full _ p₁
  refine ⟨_,n,serve u a' p₁ b',n₀,p₂,?_⟩
  intro G g E e
  obtain ⟨T,j,k₀⟩ := o M g
  have i : Induces V e ζ π Γ P A T G := fun _ y _ => k₀ _ y
  refine ⟨T,j,?_⟩
  intro hit
  refine ⟨fun x => ⟨_,(recognize sys h c m d M u n₀ p₂ g i).mpr
    ⟨rfl,g.weaker _ x _ b',(hits_graph sys.iter.orderOn M).mp (master_hits M a' g x)⟩⟩,
      fun _ => recognize sys h c m d M u n₀ p₂ g i,
      fun _ x => (reads_actual sys h c m d M u n₀ p₂ g i x).2⟩

end IU13B2.Dyadic.InternalTree.Loom
