import RiseSameHull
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

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

def ProperAt (V : ZFCModel.{0}) (P L A : V.obj) :=
  ∀ p, V.mem p P → V.mem p A → ∃ q, V.atPair L q p ∧ Reading.Master V P L A q

theorem proper_rule (sys : System V P L T D₀ φ₀ ψ₀) (h : Universe V k χ H)
    (i : V.mem P H) (o : V.mem V.omegaTwo H) (j : V.mem Y H) (d : Supplies V P Y) :
    Enough V H (fun A => Count V A → V.mem V.omega A → Ready V P L A) := by
  have b := (tuples h).both ((full V H h.transitive).both (prefixes h))
  have s := (domain_rule sys.iter h o).both (adjacent_rules h o)
  have l := (lift_sets h i L).both (retrieval h i L)
  have z := include_all (S := V.singleton P) (H := H)
    (fun _ u => (((V.laws.pair_spec _ _ _).mp u).elim id id).symm ▸ i) (Cross.single_count V P)
  apply (b.both (s.both (l.both (z.both (indexed_rules sys h i j d))))).apply
  rintro A _ ⟨⟨t,u,v⟩,⟨a,e,f⟩,⟨w,p⟩,inc,g⟩ c n
  exact ⟨u _ n (sub_bound (refl _)) _ V.laws.infinity.1.1,
    inc n _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),a u,e,f,v,g ⟨c,n,t⟩,
    w,p t,onto_of_small c ⟨_,n⟩⟩

theorem proper_through_two (sys : System V P L T D₀ φ₀ ψ₀) :
    ∃ y, ∀ k χ H, Universe V k χ H → V.mem y H →
      ∃ f, Rule V H f ∧
        (∀ S, V.sub S H → Count V S → ∃ A, V.sub S A ∧ V.sub A H ∧ Count V A ∧
          V.mem V.omega A ∧ Closed V H f A) ∧
        ∀ A, V.sub A H → Count V A → V.mem V.omega A → Closed V H f A →
          ProperAt V P L A ∧ ∀ i, V.mem i V.omegaTwo → V.mem i A → Works V P L A i := by
  obtain ⟨Y,d⟩ := supplies V P
  let J₀ := [P,Y,V.omegaTwo]
  refine ⟨dataSet V V.empty J₀,?_⟩
  intro k χ H h i
  have a := h.transitive _ i
  have m (x) (e : x ∈ J₀) := a _ ((data_iff J₀).mpr (.inr (.inr e)))
  obtain ⟨f,r,b⟩ := proper_rule sys h (m _ (by simp [J₀])) (m _ (by simp [J₀]))
    (m _ (by simp [J₀])) d
  refine ⟨f,r,?_,?_⟩
  · intro S l c
    have v : V.sub (dataSet V S []) H := by
      intro x g
      rcases (data_iff _).mp g with z|rfl|z
      · exact l _ z
      · exact a _ ((data_iff _).mpr (.inr (.inl rfl)))
      simp at z
    obtain ⟨A,u,w,z,t⟩ := closure r v (data_count [] c)
    exact ⟨_,fun _ g => u _ ((data_iff _).mpr (.inl g)),w,z,
      u _ ((data_iff _).mpr (.inr (.inl rfl))),t⟩
  intro A s c n l
  have ready := b A s l c n
  exact ⟨fun _ => master sys ready,fun _ => every_cut sys ready⟩

end IU13B2.Dyadic.InternalTree.Rise
