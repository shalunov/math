import WeftReadback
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
variable {T₁ π₀ Z J : V.obj} {forms : List Formula}

variable {X₁ Y₁ : V.obj} {M : Presentation O}

def AcrossTuples (sys : System V P L T D₀ φ ψ) (M : Presentation (internalOrder sys.iter.orderOn))
    (ζ : Formula) (π k Γ B A b π₀ τ d r v X Y n p q X₁ Y₁ T₁ S : V.obj) :=
  ∀ {G} (g : Generic (internalOrder sys.iter.orderOn) G),
    let E := extension M g
    let e := checkInclusion M g
    let test := OutputTest E (e.j π) (e.j X₁) (e.j Y₁) (e.j T₁) (e.j S)
      (e.j π₀) (e.j d) (e.j r) (e.j X) (e.j Y) (e.j v) (e.j n)
    (∃ K u, test K u) ∧
    ∃ s t, Collects E (e.j V.omegaTwo) (e.j B) (filterObj M g) s ∧
      (∀ a, V.mem a V.omegaTwo → ∃ Q R, ∃ j : Cross.Stage V P L T D₀ Q R a,
        ∃ N X Y S u, Mounted j N X Y S ∧ Obtained j M g k u (E.app s (e.j a))) ∧
      (∀ p, V.mem p P → (p ∈ G ↔ ∀ a x, V.atPair p a x → At V e G ζ π Γ a x (E.app s (e.j a)))) ∧
      E.mem t (C E) ∧ TapeOf E (e.j π) (e.j b) s t ∧
      ∀ K u, test K u →
        (q ∈ G → E.mem t K) ∧ (E.mem t K ↔ p ∈ G ∧ Hits V P L A G) ∧
          (E.mem t K → E.mem (g.name τ) (C E) → g.name τ = E.app u t)

def FullReading (sys : System V P L T D₀ φ ψ) (M : Presentation (internalOrder sys.iter.orderOn)) :=
  ∃ π B k Γ θ ζ B', Grid V π ∧ Numbering V B k ∧ Encodes θ Printed ∧ Encodes ζ Rise.Light ∧
    Workbook V φ θ P L π k Γ ∧ Watcher V ζ π Γ P B' ∧
  ∀ S τ, Count V S → ∀ forms (params : List V.obj),
  ∃ α χ H A U f b π₀ d r v X Y Z, Universe V α χ H ∧
    Setup M H A U f S b π₀ τ d r v X Y Z forms ∧ Rise.Ready V P L A ∧ BitGuard V ζ P L Γ A ∧
    (∀ x ∈ params, V.mem x A) ∧
  ∃ X₁ Y₁ T₁ J, Network V ζ Γ P b X₁ Y₁ T₁ J ∧
  ∀ p, V.mem p P → V.mem p A →
    ∃ q n, Serves M A b π₀ τ d r v X Y p q ∧ V.mem n V.omega ∧ V.app b n = p ∧
      (∃ K u, OutputTest V π X₁ Y₁ T₁ J π₀ d r X Y v n K u) ∧
      AcrossTuples sys M ζ π k Γ B' A b π₀ τ d r v X Y n p q X₁ Y₁ T₁ J

theorem borel_reading [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) : FullReading sys M := by
  obtain ⟨π,B,k,Γ,θ,ζ,y,z,c,l,h,_⟩ := precompute sys
  obtain ⟨B',w₀⟩ := watcher V ζ π Γ P
  refine ⟨π,B,k,Γ,θ,ζ,B',y,z,c,l,h,w₀,?_⟩
  intro S τ s forms params
  obtain ⟨_,_,_,A,_,_,b,_,_,_,_,_,_,_,a,u,m,d,t⟩ := guarded_setup sys M ζ Γ S τ s forms params
  obtain ⟨_,_,_,_,net⟩ := network ζ Γ P u.read.domain
  have program := network_program sys h c u.read.domain net
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,u,m,d,t,_,_,_,_,net,?_⟩
  intro p p₀ p₁
  obtain ⟨q,r,w⟩ := Rise.master sys m p₀ p₁
  have a' := (master_graph sys.iter.orderOn M).mpr w
  have b' : Refines (internalOrder sys.iter.orderOn) q p := ⟨w.1,p₀,r⟩
  obtain ⟨n,n₀,p₂⟩ := u.read.full _ p₁
  refine ⟨_,n,serve u a' p₁ b',n₀,p₂,output_test program.1 u.read.tags _ _ _ _ _ _,?_⟩
  intro G g E e test
  obtain ⟨s',r'⟩ := collect_stems E (e.j V.omegaTwo) (e.j B') (filterObj M g)
  have b₀ := lift_map e u.read.domain
  rw [e.natural] at b₀
  obtain ⟨t',t₀,v⟩ := encode_tuple (grid_up y e) b₀ s'
  obtain ⟨truth,ind⟩ := tuple_inside sys y z h c l w₀ M g r'
  have i : Induces V e ζ π Γ P A (fun a => E.app s' (e.j a)) G := fun _ y _ => ind _ y
  refine ⟨output_test (program.2 e) (old_real e u.read.tags) _ _ _ _ _ _,s',t',r',truth,ind,t₀,v,?_⟩
  intro K v' j
  have out := actual_output sys h c net m d M u n₀ p₂ g r'.1 v i t₀ j
  exact ⟨fun x => out.1.mpr ⟨g.weaker _ x _ b',(hits_graph sys.iter.orderOn M).mp
    (master_hits M a' g x)⟩,out⟩

end IU13B2.Dyadic.InternalTree.Loom
