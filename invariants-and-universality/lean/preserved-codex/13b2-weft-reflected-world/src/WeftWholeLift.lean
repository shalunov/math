import WeftProjection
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

theorem extend_cut [Countable V.obj] (it : Iteration V P L T D₀) (i : V.mem a V.omegaTwo)
    (c : Cut V P a Q) (g : Generic (internalOrder (cut_order it.orderOn c)) G) :
    ∃ I, Generic (internalOrder it.orderOn) I ∧ segment V I Q = G := by
  classical
  have h := (meeting_iff _).mp g
  obtain ⟨p,j⟩ := h.inhabited
  obtain ⟨p₀,p₁⟩ := (c _).mp (h.inside _ j)
  have : Nonempty V.obj := ⟨p⟩
  obtain ⟨b,f⟩ := exists_surjective_nat V.obj
  let R := {x : V.obj // InFibre V P a G x}
  have step (n : ℕ) (x : R) : ∃ y : R, V.atPair L y.val x.val ∧
      (DenseOn V P L (b n) → V.mem y.val (b n)) := by
    by_cases v : DenseOn V P L (b n)
    · obtain ⟨y,w,l,u⟩ := dense_fibre it i c h v x.property
      exact ⟨⟨y,w⟩,l,fun _ => u⟩
    exact ⟨x,it.orderOn.refl _ x.property.1,fun m => (v m).elim⟩
  let seq : ℕ → R := Nat.rec ⟨p,p₀,p,j,earlier_prefix it p₀ p₁⟩
    (fun n x => (step n x).choose)
  have chain (m n : ℕ) (l : m ≤ n) : V.atPair L (seq n).val (seq m).val := by
    induction n,l using Nat.le_induction with
    | base => exact it.orderOn.refl _ (seq _).property.1
    | succ n _ ih =>
      exact it.transitive _ _ _ (seq (n+1)).property.1 (seq n).property.1 (seq m).property.1
        (step n (seq n)).choose_spec.1 ih
  let I := {x | V.mem x P ∧ ∃ n, V.atPair L (seq n).val x}
  have j₀ (n) : (seq n).val ∈ I := ⟨(seq n).property.1,n,chain _ _ le_rfl⟩
  have l : Meets V P L I := by
    refine ⟨fun _ x => x.1,⟨_,j₀ 0⟩,?_,?_,?_⟩
    · rintro x y ⟨w,n,k⟩ r t
      exact ⟨r,n,it.transitive _ _ _ (seq n).property.1 w r k t⟩
    · rintro x y ⟨w,n,k⟩ ⟨u,m,v⟩
      exact ⟨_,j₀ (max n m),it.transitive _ _ _ (seq _).property.1 (seq n).property.1 w
        (chain _ _ (le_max_left n m)) k,it.transitive _ _ _ (seq _).property.1 (seq m).property.1 u
        (chain _ _ (le_max_right n m)) v⟩
    intro D d
    obtain ⟨n,rfl⟩ := f D
    exact ⟨_,(step n (seq n)).choose_spec.2 d,j₀ (n+1)⟩
  refine ⟨I,(meeting_iff _).mpr l,maximal_filter (cut_order it.orderOn c)
    (Bank13B2.project it.projections i c l) h ?_⟩
  rintro x ⟨⟨x₀,n,r⟩,x₁⟩
  obtain ⟨v,y,y₀,z⟩ := (seq n).property
  exact h.weak _ _ y₀ x₁ ((it.projections.restrict _ i _ _ v z).2.2.1 _ x₀ ((c _).mp x₁).2 r)

end IU13B2.Dyadic.InternalTree.Loom
