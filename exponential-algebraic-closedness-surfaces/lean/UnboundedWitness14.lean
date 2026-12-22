module
public import SingleWitness14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open Path.RealSigns EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Geo
variable {S I : Type} {n : ℕ}
def dilated (F : (I→ℝ)→Set (Space (n+1))) (d : Option I→ℝ) :=
  {z:Space (n+1)|Local.put (d none*z 0) (Fin.tail z)∈ F (d∘some)}
theorem dilated_form {F : (I→ℝ)→Set (Space (n+1))} (h : Format false F) : Format false (dilated F) := by
  let U := joint (parameters (Option I)) (vars (n+1))
  have hx : V false U Prod.fst := fun i=>.var (.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have hv : V false U Prod.snd := fun j=>.var (.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  exact evalFormat h (x:=fun a => a.1 ∘ some) (fun i=>hx (some i)) (putTerms (Ruled.mul_term (hx none) (hv 0)) (fun j=>hv j.succ))
theorem dilated_shadow (F : (I→ℝ)→Set (Space (n+1))) (v : ℝ→Space n) (q : I→ℝ) (D : ℝ) :
    shadow (dilated F) (Exact14.field q D) v = (fun u : ℝ=>D*u) ⁻¹' shadow F q v := rfl

/-- A genuinely nonlinear unbounded real quantifier. No bounds at all on
the output, witness, real parameters, or the intermediate circuit values.
The graph of the one-parameter curve may enter a fixed semialgebraic
relation defined using arbitrary further quantifier alternations. -/
theorem circuit_witness (path : Fin n→Circuit.Code S) (q : S→I→ℝ)
    {F : (I→ℝ)→Set (Space (n+1))} (hf : Format false F) :
    ∃ K:ℕ,∀x, interior (shadow F (q x) (fun t j=>(path j).run x t))=∅ →
      Size (fun y=>y∈shadow F (q x) (fun t j=>(path j).run x t)) K := by
  classical
  let P := S×ℝ
  let xq := fun (x:P)=>Exact14.field (q x.1) x.2
  let v := fun (x:P) t j=>(path j).run x.1 t
  have bind (g : Circuit.Code S) : ∃f : Circuit.Code P,∀x t,f.run x t=g.run x.1 t := by
    induction g with
    | var i => exact ⟨.var (i.map fun k (x:P)=>k x.1),by cases i <;> intros <;> rfl⟩
    | bin o a d ha hd =>
      obtain ⟨c,hc⟩ := ha;obtain ⟨e,he⟩ := hd
      refine ⟨.bin o c e,fun x t=>?_⟩
      change o.apply (c.run x t) (e.run x t) = o.apply (a.run x.1 t) (d.run x.1 t)
      rw [hc,he]
    | unary o a ha =>
      obtain ⟨c,hc⟩ := ha
      exact ⟨.unary o c,fun x t=>congrArg (value o) (hc x t)⟩
  have hx (i) : (circuitRing P).test (fun z:P×ℝ=>xq z.1 i) := ⟨.var (some (fun x:P=>xq x i)),fun _ _=>rfl⟩
  have hv (j) : (circuitRing P).test (fun z:P×ℝ=>v z.1 z.2 j) := by
    obtain ⟨f,h⟩ := bind (path j)
    exact ⟨f,fun x t=>(h x t).symm⟩
  obtain ⟨K,H⟩ := single_witness_bounded (circuit_control P) hx hv (dilated_form hf)
  refine ⟨K,fun x h s hs=>?_⟩
  obtain ⟨A,hA⟩ := (s.finite_toSet.image (fun y:ℝ=>|y|)).bddAbove
  let D := max 1 A
  have pos : 0<D := (zero_lt_one: (0:ℝ)<1).trans_le (le_max_left ..)
  have cancel₁ (y : ℝ) : D*(y/D)=y := by field_simp
  have cancel₂ (y : ℝ) : D*y/D=y := by field_simp
  let Y := shadow F (q x) (fun t j=>(path j).run x t)
  have eq : shadow (dilated F) (xq (x,D)) (v (x,D)) = (fun t:ℝ=>D*t) ⁻¹' Y := dilated_shadow _ _ _ _
  have continuousInverse : Continuous (fun y:ℝ=>y/D) := continuous_id.div_const D
  have hthin : interior (shadow (dilated F) (xq (x,D)) (v (x,D)))=∅ := by
    rw [eq];apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    have localY : (fun y:ℝ=>y/D) ⁻¹' interior ((fun t:ℝ=>D*t) ⁻¹' Y) ⊆ Y := by
      intro y hy
      have inside : D*(y/D)∈Y := interior_subset (s:=(fun t:ℝ=>D*t) ⁻¹' Y) hy
      simpa [cancel₁] using inside
    have inc := interior_maximal localY (isOpen_interior.preimage continuousInverse)
    have mem : D*t∈interior Y := by
      apply inc;rw [mem_preimage];simp only [cancel₂];exact ht
    rw [show interior Y=∅ from h] at mem;exact mem
  have inj : Function.Injective (fun y:ℝ=>y/D) := fun a c e=> (div_left_inj' pos.ne').mp e
  have Q := H (x,D) hthin (s.image (fun y=>y/D)) (by
    rintro _ hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    refine ⟨?_,?_⟩
    · rw [abs_div,abs_of_pos pos,div_le_one pos];exact (hA ⟨y,hy,rfl⟩).trans (le_max_right ..)
    rw [eq];change D*(y/D)∈Y
    simpa [cancel₁] using hs y hy)
  simpa [Finset.card_image_of_injective _ inj] using Q
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
