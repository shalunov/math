import RelayPairedHits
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
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def filtered (V : ZFCModel.{0}) (T : V.obj) (G : Set V.obj) := {x | x ∈ G ∧ V.mem x T}

theorem pair_mem (h : Generic (tripleOrder W) G) (t : Triple W (V.ordered a y)) :
    V.ordered a y ∈ G ↔ a ∈ firstFilter V G ∧ (emb (factor_first h)).j y ∈ secondFilter h := by
  exact (show V.ordered a y ∈ G ↔ V.ordered a y ∈ Cross.joint W (factor_first h) (secondFilter h)
    from by rw [factor_eq]).trans (Cross.joint_iff _ t)

theorem TripleDomain.hits (u : TripleDomain V U P Q T L)
    (o : CandidateOps V U) (c : CoveredCut V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U)
    (g : FirstMaster V U X P p F f (V.sUnion F)) (e : Edges V X Q (V.sUnion F) R)
    (h : Generic (tripleOrder W) G) (a : V.sUnion F ∈ firstFilter V G) :
    Hits V T L U (filtered V T G) := by
  intro D i d
  obtain ⟨N,n,t⟩ := u.flip _ i
  obtain ⟨Y,y⟩ := tables V Q N F
  have b : DenseOn V Q R Y := by
    refine ⟨fun _ j => ((y _).mp j).1,?_⟩
    intro x j
    obtain ⟨_,_,k,l,m,z⟩ := u.reach r w i d j g.filter
    have f₀ := factor_first h
    have p₀ := f₀.weaker _ a _ (g.extendsFilter _ k)
    have t₀ := ((w _).mp l).2
    have t₁ := ((w _).mp j).2
    refine ⟨_,(y _).mpr ⟨l,_,k,(t.2 _ _ l (g.filter.sub _ k)).mpr m⟩,
      (relative_edge o.1.1.1.toBasis r w g e f₀ a l j).mpr ?_⟩
    exact ⟨((emb f₀).mem _ _).mpr t₀,((emb f₀).mem _ _).mpr t₁,
      (compare_at W f₀ t₀ t₁).mpr ⟨_,p₀,z⟩⟩
  obtain ⟨_,m,_,l⟩ := on_second_dense o c r w q v s g e (factor_first h) a (factor_second h) n y b
  obtain ⟨x,_,k,j⟩ := (y _).mp m
  have z := (t.2 _ _ x (g.filter.sub _ k)).mp j
  have t₀ := d.1 _ z
  exact ⟨_,⟨(pair_mem h (u.big r w t₀)).mpr
    ⟨(factor_first h).weaker _ a _ (g.extendsFilter _ k),l⟩,t₀⟩,
    r.model.transitive _ u.stock _ t₀,z⟩

end IU13B2.Dyadic.InternalTree.Loom
