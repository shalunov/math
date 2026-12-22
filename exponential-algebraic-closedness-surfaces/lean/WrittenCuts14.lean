module
public import OracleTree14
public import TotalProjection14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open Path.RealSigns EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Geo
variable {S I J : Type} {n : ℕ}
theorem Program.Writes.pull {α β:Type} {f:(β→ℝ)→ℝ} (h : Program.Writes f) (σ : β→α) :
    Program.Writes (fun v=>f (v ∘ σ)) := by
  intro γ ρ k;exact h (ρ ∘ σ) k
abbrev writtenRing := Program.totalRing
theorem written_germs {f : S×ℝ→ℝ} (h : (writtenRing S).test f) :
    ∃K,∀x,∃T:Finset ℝ,T.card≤K ∧ ∀t∉T,Program.Germ (fun y=>f (x,y)) t := by
  obtain ⟨g,hg,run⟩ := h
  simpa only [run,Function.comp_id] using Program.written_germ hg id
/-- All alternating algebraic quantifiers may use arbitrary values of actual
ordered-field exp/arctan terms, including pole values and discontinuous
internal comparisons. -/
theorem written_path {q : S→I→ℝ} {v : S→ℝ→Space n}
    (hv : ∀i,(writtenRing S).test (fun z : S×ℝ=>v z.1 z.2 i))
    {F : (I→ℝ)→Set (Space n)} (hF : Format false F) :
    BoundaryFinite (fun z:S×ℝ=>v z.1 z.2∈F (q z.1)) := by
  let A := writtenRing S
  let k := fun z:S×ℝ=>(q z.1,v z.1 z.2)
  apply Program.total_sign_boundary (eliminate (projection tarski_query) hF A k ?_)
  rintro _ (⟨_,⟨j,rfl⟩,rfl⟩|⟨_,⟨j,rfl⟩,rfl⟩)
  · have h : A.test (fun z:S×ℝ=>q z.1 j) := ⟨fun w=>w (some (fun x:S=>q x j)),Program.writes_var (some (fun x:S=>q x j)),fun _ _=>rfl⟩
    exact ⟨by simpa only [k,Complex.ofReal_re] using h,by simpa only [k,Complex.ofReal_im] using A.const 0⟩
  exact ⟨by simpa only [k,Complex.ofReal_re] using hv j,by simpa only [k,Complex.ofReal_im] using A.const 0⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
