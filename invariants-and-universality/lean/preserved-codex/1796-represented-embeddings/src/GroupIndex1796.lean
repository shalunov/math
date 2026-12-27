import DenseReadback1796

/-! Actual product and base names for the quotient groups. A single
powerset enumeration codes dense subgroups even of larger named groups.
The identification of equal dense diagrams has a named label relation. -/
noncomputable section
namespace IU1796.GroupDiagram
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open InvariantsUniversality.ModelHistory FixedCardinal FixedCardinal.SectionHost
open IU1796.Groups IU1796.Groups.Points
universe u v
variable {κ θ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
  {M : Hull.{u}} {A : WTests.{u}}

theorem group_names :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ A : WTests.{u}, Own M A →
      ∀ (a : Local M A) (s : Base G a),
      letI := s.basis.topology
      ReadsGroup G K Points.raw (multGraph A) (IU1631.graph A.U) (U G a) := by
  filter_upwards [diagonal fun D : WTests.{u} =>
    (own (multGraph D)).and (own (IU1631.graph D.U))] with M t G D hd a s
  let _ := s.basis.topology
  refine ⟨(t _ hd).1,(t _ hd).2,Points.owned,?_,?_,?_,s.basis_at⟩
  · intro x y
    exact ⟨fun e => Points.ext e,by rintro rfl; exact reflexive _ _⟩
  · intro x y z
    rw [In,triple,graph_mem]
    constructor
    · intro e
      exact Points.ext (Same.trans (Points.mul x y) (Same.symm (G.inf.mp e).2))
    · rintro rfl
      exact G.meet (G.meet x.full y.full) (Points.mul x y)
  · intro i x
    have eq : Same G (Raw.read (IU1631.graph D.U) i.val) (D.U i.val) :=
      G.mono (IU1631.graph_read D.U _).ge G.top
    exact ⟨fun m => In.move m (reflexive G _) eq,fun m => In.move m (reflexive G _) eq.symm⟩

def LabelGraph {G : Generic M B} {D E : Type v} [Group D] [TopologicalSpace D]
    [Group E] [TopologicalSpace E] (P : Data G κ D) (Q : Data G κ E) (e : D ≃ₜ* E) : Prop :=
  ∃ f : Color κ → Color κ → B, Has M f ∧ ∀ i j : Trace M (Color κ),
    G.holds (f i.val j.val) ↔ e (P.d i) = Q.d j

theorem labeled (κ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M B, ∀ (D E : Type v)
      [Group D] [TopologicalSpace D] [Group E] [TopologicalSpace E]
      (P : Data G κ D) (Q : Data G κ E) (e : D ≃ₜ* E),
      (∀ i, e (P.d i) = Q.d i) → LabelGraph P Q e := by
  filter_upwards [diagonalS fun f : Color κ → Color κ → Color κ → B =>
    diagonalS fun i => has (f i)] with M m G D E _ _ _ _ P Q e k
  obtain ⟨f,hf,tab⟩ := Q.product
  obtain ⟨i,hi⟩ := Q.onto 1
  refine ⟨_,m _ hf _ i.property,fun j l => ?_⟩
  rw [tab,hi,one_mul,k]

def Bound (h : ℵ₀ ≤ κ) (G : Generic M B) : Prop :=
  ∃ L : Name B, Own M L ∧
    (∀ i : Color (2 ^ κ), Has M i → ∃ x, Link G (Power.name B κ) L i x) ∧
    (∀ (D : Type v) [Group D] [TopologicalSpace D] (P : Data G κ D),
      ∃ i, Numbered h G L i P) ∧
    ∀ i : Color (2 ^ κ), ∀ (D E : Type v) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
      [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (P : Data G κ D) (Q : Data G κ E),
      Numbered h G L i P → Numbered h G L i Q →
      ∃ e : D ≃ₜ* E, LabelGraph P Q e ∧ (∀ j, e (P.d j) = Q.d j) ∧
        (∀ j, e ⁻¹' Q.U j = P.U j) ∧
        ∀ T : Set GroupIdentity, SatisfiesGroupIdentities D T ↔ SatisfiesGroupIdentities E T

theorem bound (h : ℵ₀ ≤ κ) :
    ∀ᶠ M in club, ∀ G : Generic M B, Conclusion G κ θ → Bound.{u,v} h G := by
  filter_upwards [represent.{u,v} (B := B) h,labeled.{u,v} (B := B) κ] with M r names G c
  obtain ⟨L,hl,slots,fn,_,onto⟩ := c.powerGraph
  refine ⟨L,hl,slots,?_,?_⟩
  · intro D _ _ P
    obtain ⟨x,hx,hp,d⟩ := r G D P
    obtain ⟨i,hi,t⟩ := onto _ hx hp
    exact ⟨i,hi,x,t,d⟩
  · rintro i D E _ _ _ _ _ _ P Q ⟨hi,x,t,a⟩ ⟨_,y,s,b⟩
    obtain ⟨e,f,g⟩ := rigid (fn _ hi _ _ t s) a b
    refine ⟨e,names G D E P Q e f,f,g,fun T => ?_⟩
    exact ⟨groupIdentities_of_surjective e.toMulEquiv.toMonoidHom e.surjective,
      groupIdentities_of_injective e.toMulEquiv.toMonoidHom e.injective⟩

end IU1796.GroupDiagram
