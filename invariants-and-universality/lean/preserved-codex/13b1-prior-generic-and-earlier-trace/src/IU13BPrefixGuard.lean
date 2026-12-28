import IU13BPrefixChild

namespace IU13B1.Causal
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

open IU13B1.Supports
variable {i c m w : V.obj}
variable {δ : Rule}
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable {Ω₁ : IU11121.Forcing.Order V.toSets} {M₁ : Presentation Ω₁}
variable {h : V.obj}
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {U₀ ρ₀ f₀ f' u' g' z' C' B' τ' t' U' : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable {N : V.obj} {α γ Λ : V.obj} {φ₀ ψ₀ : Formula}


theorem guard_value 
    (M : Presentation Ω) (N I v n : V.obj) :
    ∃ ν, ∀ {G}, ∀ g : Generic Ω G, g.mem (g.name n) (g.name N) →
      let E := extension M g
      let z := interpret E (g.name I) (g.name v)
      g.mem (g.name ν) (g.name N) ∧ (g.mem z (g.name N) → g.name ν = z) := by
  obtain ⟨φ,k⟩ := guardF
  obtain ⟨Λ,r⟩ := atom_name M N
  obtain ⟨ν,t⟩ := TraceName.restrict M Λ φ (push I (push v (push n (V.env N))))
  refine ⟨ν,?_⟩
  intro G g j E z
  have bit (x) : g.mem x (g.name ν) ↔ g.mem x (g.name Λ) ∧
      ((g.mem z (g.name N) ∧ g.mem x z) ∨ (¬g.mem z (g.name N) ∧ g.mem x (g.name n))) := by
    refine (t g x).trans ((and_congr Iff.rfl (k E _)).trans ?_)
    change _ ∧ Guard E (g.name I) (g.name v) (g.name n) (g.name N) x ↔ _
    refine and_congr Iff.rfl ⟨?_,fun h => ⟨_,rfl,h⟩⟩
    rintro ⟨_,rfl,h⟩
    exact h
  by_cases h : g.mem z (g.name N)
  · have eq : g.name ν = z := E.laws.ext _ _ fun x =>
      (bit x).trans ⟨fun m => (m.2.resolve_right fun u => u.1 h).2,
        fun b => ⟨r g _ h _ b,.inl ⟨h,b⟩⟩⟩
    exact ⟨eq.symm ▸ h,fun _ => eq⟩
  have eq : g.name ν = g.name n := E.laws.ext _ _ fun x =>
    (bit x).trans ⟨fun m => (m.2.resolve_left fun u => h u.1).2,
      fun b => ⟨r g _ j _ b,.inr ⟨h,b⟩⟩⟩
  exact ⟨eq.symm ▸ j,fun u => (h u).elim⟩

theorem guarded_child [Countable V.obj] (M : Presentation Ω) (d₀ : Describes Condition φ₀)
    (ord : V.Ordinal a) (st : RankStage V a H)
    (pool : Pool V φ₀ M.carrier M.edges V.omega V.empty H N)
    (raw : Belongs V M.edges p n N) (hp : Ω.valid p) (I v : V.obj) :
    ∃ w, V.atPair N w p ∧ ∀ {G}, ∀ g : Generic Ω G, p ∈ G →
      let z := interpret (extension M g) (g.name I) ((checkInclusion M g).j v)
      g.mem z (g.name N) → g.name w = z := by
  obtain ⟨u,l⟩ := labels_total V M.carrier v
  obtain ⟨ν,c⟩ := guard_value M N I u n
  have h {G} (g : Generic Ω G) (i : p ∈ G) : g.mem (g.name n) (g.name N) :=
    (satisfaction M g (.mem 0 1) (push n (V.env N))).mpr ⟨_,i,raw⟩
  obtain ⟨w,t,r⟩ := pool_child M d₀ ord st pool raw hp (ν := ν) fun g i => (c g (h g i)).1
  refine ⟨w,t,?_⟩
  intro G g i
  change g.mem (interpret (extension M g) (g.name I) (check M g v)) _ → g.name w = interpret (extension M g) (g.name I) (check M g v)
  rw [check_eq M g l,r g i]
  exact (c g (h g i)).2

end IU13B1.Causal
