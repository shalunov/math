import WeftZeroPad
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
variable {φ ψ θ ζ : Formula} {D₀ D₁ Γ π₀ Z J T₁ X₁ Y₁ : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets} {forms : List Formula}

def PrefixUse (sys : System V P L T D₀ φ ψ) (c : Cut V P J Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (ζ : Formula) (π k Γ B A b π₀ τ d r v X Y n p q X₁ Y₁ T₁ S : V.obj) :=
  ∀ {G} (g : Generic (internalOrder (cut_order sys.iter.orderOn c)) G),
    let E := extension M g
    let e := checkInclusion M g
    let test := OutputTest E (e.j π) (e.j X₁) (e.j Y₁) (e.j T₁) (e.j S)
      (e.j π₀) (e.j d) (e.j r) (e.j X) (e.j Y) (e.j v) (e.j n)
    (∃ K u, test K u) ∧
    ∃ s t, Collects E (e.j V.omegaTwo) (e.j B) (filterObj M g) s ∧
      (∃ I, ∃ h : Generic (internalOrder sys.iter.orderOn) I, segment V I Q = G ∧
        ∀ a, V.mem a J → LiteralAt sys h e k a (E.app s (e.j a))) ∧
      (∀ a, V.mem a V.omegaTwo → ¬ V.mem a J → E.app s (e.j a) = E.empty) ∧
      (∀ p, V.mem p Q → (p ∈ G ↔ ∀ a x, V.atPair p a x → At V e G ζ π Γ a x (E.app s (e.j a)))) ∧
      E.mem t (C E) ∧ TapeOf E (e.j π) (e.j b) s t ∧
      ∀ K u, test K u →
        (q ∈ G → E.mem t K) ∧ (E.mem t K ↔ p ∈ G ∧ Hits V Q L A G) ∧
          (E.mem t K → E.mem (g.name τ) (C E) → g.name τ = E.app u t)

def PrefixReading (sys : System V P L T D₀ φ ψ) (c : Cut V P J Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c))) :=
  ∃ π B k Γ θ ζ B', Grid V π ∧ Numbering V B k ∧ Encodes θ Printed ∧ Encodes ζ Rise.Light ∧
    Workbook V φ θ P L π k Γ ∧ Watcher V ζ π Γ P B' ∧
  ∀ τ, ∀ forms (params : List V.obj),
  ∃ α χ H A U f b π₀ d r v X Y Z, Universe V α χ H ∧
    Setup M H A U f J b π₀ τ d r v X Y Z forms ∧ Rise.Ready V P L A ∧ BitGuard V ζ Q L Γ A ∧
    (∀ x ∈ params, V.mem x A) ∧ V.sub J A ∧ V.mem J A ∧
  ∃ X₁ Y₁ T₁ S, Network V ζ Γ Q b X₁ Y₁ T₁ S ∧
  ∀ p, V.mem p Q → V.mem p A →
    ∃ q n, Serves M A b π₀ τ d r v X Y p q ∧ V.mem n V.omega ∧ V.app b n = p ∧
      (∃ K u, OutputTest V π X₁ Y₁ T₁ S π₀ d r X Y v n K u) ∧
      PrefixUse sys c M ζ π k Γ B' A b π₀ τ d r v X Y n p q X₁ Y₁ T₁ S

theorem prefix_reading [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (b₁ : Cut V P J Q) (j : V.mem J V.omegaTwo) (j₀ : Count V J)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn b₁))) :
    PrefixReading sys b₁ M := by
  obtain ⟨π,B,k,Γ,θ,ζ,y,z,c,l,h,_⟩ := precompute sys
  obtain ⟨B',w₀⟩ := watcher V ζ π Γ P
  obtain ⟨_,it⟩ := truncation sys.iter b₁
  have sig := prior_signals sys h c b₁ (ord_mem V.laws.omegaTwo_spec.1.1 j) ζ
  refine ⟨π,B,k,Γ,θ,ζ,B',y,z,c,l,h,w₀,?_⟩
  intro τ forms params
  obtain ⟨_,_,_,A,_,_,b,_,_,_,_,_,_,_,a,u,m,d,lifts,t⟩ := cut_hull sys it M ζ Γ J τ j₀ forms (J :: params)
  have j₁ := t J (by simp)
  have dom : ClosedDomains V Q A := fun _ _ v => m.2.2.1 _ _ ((b₁ _).mp v).1
  obtain ⟨_,_,_,_,net⟩ := network ζ Γ Q u.read.domain
  have program := prefix_machine it sig u.read.domain net π
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,u,m,d,fun _ h => t _ (List.mem_cons_of_mem _ h),
    u.coords,j₁,_,_,_,_,net,?_⟩
  intro p p₀ p₁
  obtain ⟨q,r,w⟩ := every_cut sys m j j₁ Q b₁ p p₀ p₁
  have a' := (master_graph it.orderOn M).mpr w
  have b' : Refines (internalOrder it.orderOn) q p := ⟨w.1,p₀,r⟩
  obtain ⟨n,n₀,p₂⟩ := u.read.full _ p₁
  refine ⟨_,n,serve u a' p₁ b',n₀,p₂,output_test program.1 u.read.tags _ _ _ _ _ _,?_⟩
  intro G g E e test
  obtain ⟨s',r'⟩ := collect_stems E (e.j V.omegaTwo) (e.j B') (filterObj M g)
  have b₀ := lift_map e u.read.domain
  rw [e.natural] at b₀
  obtain ⟨t',t₀,v⟩ := encode_tuple (grid_up y e) b₀ s'
  obtain ⟨truth,ind⟩ := prefix_decision sys y z h c l w₀ b₁ j M g r'
  have i : Induces V e ζ π Γ Q A (fun a => E.app s' (e.j a)) G := fun _ y _ => ind _ y
  refine ⟨output_test (program.2 e) (old_real e u.read.tags) _ _ _ _ _ _,s',t',r',truth,
    fun _ v => no_coordinate b₁ M g (fun _ h => g.valid _ h) w₀ r' v,ind,t₀,v,?_⟩
  intro K v' h'
  have out := cut_readback it sig net dom lifts d M u n₀ p₂ g r'.1 v i t₀ h'
  exact ⟨fun x => out.1.mpr ⟨g.weaker _ x _ b',(hits_graph it.orderOn M).mp
    (master_hits M a' g x)⟩,out⟩

end IU13B2.Dyadic.InternalTree.Loom
