import IU13BSupportMiss

namespace IU13B1.Supports
open IU13B1.Hulls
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
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}


theorem first_failure (sys : System V P L T D φ ψ)
    (gen : Generic (internalOrder sys.iter.orderOn) G)
    (m : V.mem p P) (fail : p ∉ G) :
    ∃ i, V.mem i V.omegaTwo ∧ support V p i ∧
      ∃ x d, Bank13B2.Prefix V p i x ∧ x ∈ G ∧
      Bank13B2.Prefix V p (V.succ i) d ∧ d ∉ G := by
  obtain ⟨R,rel⟩ := V.relate V.omegaTwo P (V.env p)
    (fun s => support V (s 2) (s 0) ∧ ∃ j, j = V.succ (s 0) ∧
      Bank13B2.Prefix V (s 2) j (s 1)) (by
      unfold support Bank13B2.Prefix
      repeat first | apply ZFCModel.D.succEq | apply ZFCModel.D.atPair | apply ZFCModel.D.atom | apply ZFCModel.D.orderedEq
                   | apply ZFCModel.D.iff | apply ZFCModel.D.every | apply ZFCModel.D.both | apply ZFCModel.D.some)
  change V.Rel V.omegaTwo P R (fun i d => support V p i ∧
    ∃ j, j = V.succ i ∧ Bank13B2.Prefix V p j d) at rel
  have o := V.laws.omegaTwo_spec.1.1
  let M' := Cross.graph sys.iter.orderOn
  have w : Visible (checkInclusion M' gen) (filterObj M' gen) G := filter_mem M' gen
  have miss : ∃ i, V.mem i V.omegaTwo ∧ ∃ d, V.mem d P ∧
      (support V p i ∧ ∃ j, j = V.succ i ∧ Bank13B2.Prefix V p j d) ∧ d ∉ G := by
    apply Classical.byContradiction
    intro no
    apply fail
    apply (support_test sys gen m).mpr
    intro i hi d pr
    obtain ⟨_,_,sb,eq⟩ := sys.iter.supports _ m
    have u := sb _ ((eq _).mp hi)
    exact Classical.byContradiction fun n => no ⟨i,u,d,
      prefix_condition sys.iter m (ord_mem o (next_coord u)) pr,⟨hi,_,rfl,pr⟩,n⟩
  obtain ⟨i,hi,⟨d,_,⟨s',_,rfl,pr⟩,n⟩,least⟩ := first_missed w rel o.1 miss
  obtain ⟨x,px⟩ := prefix_exists V p i
  refine ⟨i,hi,s',x,d,px,?_,pr,n⟩
  apply (support_test sys gen (prefix_condition sys.iter m (ord_mem o hi) px)).mpr
  rintro j ⟨v,hv⟩ y py
  obtain ⟨pair,ji⟩ := (restrict_pair px _ _).mp hv
  have sub : V.sub (V.succ j) i := by
    intro k h
    rcases (V.mem_succ _ _).mp h with a|rfl
    · exact (ord_mem o hi).1 _ ji _ a
    · exact ji
  have pp := (Bank13B2.shorten px sub).mp py
  exact least j ji y (prefix_condition sys.iter m (ord_mem o (next_coord (o.1 _ hi _ ji))) pp)
    ⟨⟨v,pair⟩,_,rfl,pp⟩

end IU13B1.Supports
