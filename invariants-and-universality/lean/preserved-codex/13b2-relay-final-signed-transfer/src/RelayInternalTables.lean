import RelayInternalSlots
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

noncomputable def localRequests (V : ZFCModel.{0}) (forms : List Formula) :=
  requestNames V ((needList V forms).choose)

def sampled (V : ZFCModel.{0}) (Y f B : V.obj) (φ : Formula) (s : Nat → V.obj) :=
  Sat V Y (push B (push V.omega (V.app f ∘ s))) φ

theorem SampleExtension.sampled_iff
    (h : SampleExtension M (requestNames V l) forms X A U f B Y G)
    (r : φ ∈ forms) {s : Nat → V.obj}
    (m : genericLabel V M.carrier N) (i : V.mem N A)
    (n : Checked V M.carrier V.omega a) (j : V.mem a A)
    (w : allChecked M r₀ s) (u : ∀ t, V.mem (r₀ t) A) (t : ∀ b, V.mem (s b) A) :
    sampled V Y f B φ r₀ ↔ atVote M G (push N (push a s)) φ := by
  have e : sampleName V B f ∘ push N (push a s) = push B (push V.omega (V.app f ∘ r₀)) := by
    funext b
    rcases b with _|(_|b)
    · exact h.label i m
    · exact (h.checked h.hull.c.hull.nat j n).trans h.hull.c.omega
    exact h.checked (u _) (t _) (w b)
  unfold sampled
  rw [←e]
  apply Iff.symm
  exact h.truth _ r _ (by rintro (_|(_|k)); exact i; exact j; exact t k)

structure BallotBox (M : Presentation O) (forms : List Formula) (X A U f B Y : V.obj)
    (G : Set V.obj) : Prop where
  hull : InnerHull V (ownDense :: localRequests V forms) X A U f
  elect : Elector M A G
  vis : Visible (diagonal V) B (ownFilter V A f G)
  rangeCode : ∃ Z, V.Product U U Z ∧ Y = interpret V B Z

theorem BallotBox.extension (b : BallotBox M forms X A U f B Y G) :
    SampleExtension M (localRequests V forms) forms X A U f B Y G := by
  have h := b.hull
  have k : preparedNames V A := (needSampleNames V).choose_spec A
    (fun _ i => h.honest _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl i))))
  have j := (needList V forms).choose_spec A
    (fun _ i => h.honest _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr i))))
  have i := b.elect
  have n : NameSlice M X A U f [] G := ⟨h.transitive,h.c,k.2.2 _ _ _ i.hasP i.hasL,i.localF⟩
  obtain ⟨Z,z,rfl⟩ := b.rangeCode
  obtain ⟨tr,old,ω,sm,_⟩ := n.domain_data b.vis (k.2.1 X) i.hasP z
  have model := n.model b.vis z
  refine ⟨h,i,b.vis,own_order h.c i.hasP i.hasL (graph_order M),
    ?_,model.domain,tr,old,ω,sm,?_⟩
  · apply (own_local (h.dense (by simp)) h.transitive (by simp) i.hasP i.hasL).mpr
    rw [trace_filter i.localF]
    exact i.localF
  exact fun _ u _ d => i.truth d model (j _ u)

end IU13B2.Dyadic.InternalTree.Loom
