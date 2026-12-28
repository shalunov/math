import IU13BPrefixGuard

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


theorem desk_name (M : Presentation Ω) (o : V.Ordinal d) (m : V.Map f A U)
    (space : V.Product d A K) (E W j i : V.obj) :
    ∃ I, ∀ {G}, ∀ g : Generic Ω G, Desk M g E W f j d K i (g.name I) := by
  obtain ⟨β,s⟩ := name_chart M o space E W f j
  have h : Uniform (fun V u => ∃ p, V.mem p (u 1) ∧ V.atPair (u 3) p (u 0) ∧
      early V p (u 5) ∧ Pass V (u 2) (u 4) p) := by
    unfold early support Pass
    packetFO
  obtain ⟨φ,t⟩ := h
  let val := fun x => (labels_total V M.carrier x).choose
  obtain ⟨I,b⟩ := TraceName.restrict M (val U) φ
    (push (val E) (push (val W) (push (val f) (push β (V.env (val i))))))
  refine ⟨I,?_⟩
  intro G g
  let e := checkInclusion M g
  let B := extension M g
  have old (x) : g.name (val x) = e.j x :=
    (check_eq M g (labels_total V M.carrier x).choose_spec).symm
  refine ⟨_,s g,?_⟩
  intro z
  refine (b g z).trans ((and_congr Iff.rfl (t B _)).trans ?_)
  change (B.mem z (g.name (val U)) ∧ ∃ p, B.mem p (g.name (val E)) ∧
    B.atPair (g.name (val f)) p z ∧ early B p (g.name (val i)) ∧
      Pass B (g.name (val W)) (g.name β) p) ↔ _
  rw [old,old,old,old,old]
  apply and_iff_right_of_imp
  rintro ⟨_,_,y,_⟩
  exact (pair_domain (StemCode.lift_map e m) y).2

theorem Desk.unique {g : Generic Ω G} {I J : (extension M g).obj}
    (l : Desk M g E W f j d K i I) (r : Desk M g E W f j d K i J)
    (o : V.Ordinal d) (space : V.Product d A K) : I = J := by
  obtain ⟨X,t,h⟩ := l
  obtain ⟨Y,u,k⟩ := r
  let e := checkInclusion M g
  obtain rfl := t.unique (ordinal_up e o) (product_up e space) u
  exact history_eq h k

end IU13B1.Causal
