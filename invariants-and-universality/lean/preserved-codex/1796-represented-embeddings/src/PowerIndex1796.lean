import DiagramRigidity1796

/-! One internal graph indexes the presentation codes for every exponent.
A slot carrying an eligible code determines its completed space, up to
an isometry represented by the same streams on the two sides. The graph
also has slots for subsets that do not describe rational spaces. -/
noncomputable section
namespace IU1796.Diagram
open Cardinal Filter Topology EastonBV IU1631 IU1794 IU1794.Extension UniformSpace ClarksonHost
open FixedCardinal FixedCardinal.SectionHost
universe u v
variable {κ θ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
  {M : Hull.{u}} {G : Generic M B}
attribute [local instance] realSpace restricted codedSpace

def IndexBound (h : ℵ₀ ≤ κ) (G : Generic M B) : Prop :=
  ∃ (L : Name B) (F : Subfield ℝ) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G),
    Own M L ∧
    (∀ i : Color (2 ^ κ), Has M i → ∃ x, Link G (Power.name B κ) L i x) ∧
    (∀ i : Color (2 ^ κ), Has M i → ∀ x y, Link G (Power.name B κ) L i x →
      Link G (Power.name B κ) L i y → Same G x y) ∧
    (∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D]
        (P : IU1796.Presentation G (Color κ) D),
      ∃ (i : Color (2 ^ κ)) (S : Submodule F (Completion D)) (hn : ∀ x : S, ‖x‖ ∈ F),
        Numbered h G L i P ∧ Completes P S ∧
          ∀ (p : F) (hp : 2 < p), Law hf pw hn p (pos_of_two hp) ↔ Clarkson p.val D) ∧
    ∀ (i : Color (2 ^ κ)) (D E : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D]
        [NormedAddCommGroup E] [NormedSpace ℚ E]
        (P : IU1796.Presentation G (Color κ) D) (Q : IU1796.Presentation G (Color κ) E)
        (S : Submodule F (Completion D)) (T : Submodule F (Completion E)),
      Numbered h G L i P → Numbered h G L i Q → Completes P S → Completes Q T →
      ∃ e : S ≃ₗᵢ[F] T, ∀ x y, e x = y ↔ SharedStream P Q x.val y.val

theorem index_bound (h : ℵ₀ ≤ κ) :
    ∀ᶠ M in club, ∀ G : Generic M B, Conclusion G κ θ → Analysis.{u,v} G κ θ →
    IndexBound.{u,v} h G := by
  filter_upwards [number.{u,v} (B := B) (θ := θ) h] with M n G c a
  obtain ⟨_,_,F,hf,pw,_,_,_,_,space⟩ := a
  obtain ⟨L,hl,slots,fn,read⟩ := n G c
  refine ⟨L,F,hf,pw,hl,slots,fn,?_,?_⟩
  · intro D _ _ P
    obtain ⟨i,t⟩ := read D P
    obtain ⟨S,hn,hs,e⟩ := space D P
    exact ⟨i,S,hn,t,hs,e⟩
  · rintro i D E _ _ _ _ P Q S T ⟨hi,x,l,d⟩ ⟨_,y,r,e⟩ s t
    exact unique_space (fn i hi x y l r) d e s t

def Enriched (H : FilterOn M Cube.Condition.{u}) : Prop :=
  ∃ (R : Generic M (CohenAlgebra K)) (G : Generic M C),
    Projects (regular _) H R ∧ Projects Cube.cube H G ∧
    Readout.{u,v} R ∧ Readout.{u,v} G ∧ PackageResults.{u,v} G ∧
    IndexBound.{u,v} fixedK_uncountable.le G ∧
    ∀ i : Color K, ∀ n : N, In G (checked _ n) (Cube.real i) ↔
      In R (checked _ n) (Power.bits (κ := ℵ₀) (fun j => IU1637Cohen.bit ℵ₀ (i,j)))

theorem enriched (h : GCH.{u}) :
    ∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M Cube.Condition.{u})) ∧
      ∀ H : FilterOn M Cube.Condition, Enriched.{u,v} H := by
  have t := (same_generic_17_9_6.{u,v}.1 h).2.1
  unfold CommonCase at t
  filter_upwards [t,index_bound.{u,v} (B := C) (θ := fixedTheta) fixedK_uncountable.le]
    with M p e
  refine ⟨p.1,fun H => ?_⟩
  obtain ⟨R,G,a,b,r,g,m,k⟩ := p.2 H
  exact ⟨R,G,a,b,r,g,m,e G g.2.2.1 g.2.2.2,k⟩

theorem exists_enriched (h : GCH.{u}) (s : Hull.{u}) (hs : s.Countable) :
    ∃ M : Hull.{u}, M.Countable ∧ s ⊆ M ∧
      ∃ H : FilterOn M Cube.Condition, Enriched.{u,v} H := by
  obtain ⟨M,hc,sub,p⟩ := cofinal (enriched.{u,v} h) hs
  obtain ⟨H⟩ := p.1 hc
  exact ⟨M,hc,sub,H,p.2 H⟩

end IU1796.Diagram
