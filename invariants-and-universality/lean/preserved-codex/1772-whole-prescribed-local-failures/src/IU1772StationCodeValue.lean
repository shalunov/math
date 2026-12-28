import IU1772StationCodeTest
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.StationCode
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}
variable (W : Space M) (B : GroundZF M)
variable (o : Digits O) (Om : O ∈ M) (Cm : C ∈ M) (nm : n ∈ M) (tm : t ∈ M) (Xm : X ∈ M) (jm : j ∈ M) (χm : χ ∈ M) (Vm : V ∈ M) (Jm : J ∈ M) (sm : s ∈ M) (Hm : H ∈ M) (Rm : R ∈ M)

include B Cm nm tm Xm jm χm Vm Jm sm Hm Rm in
theorem exists_statement (P : InternalForcing M) (col : CollectionZF M) :
    ∃ F ∈ M, Statement W (code W Om o) P.carrier P.orderCode O C n t X j χ V J s H R F :=
  indexed_exists W B col tm (vector_names W B P o Om Cm nm tm Xm jm χm Vm Jm sm Hm Rm) _

include B Cm nm tm Xm jm χm Vm Jm sm Hm Rm in
theorem statement_value (fm : F ∈ M)
    (d : Statement W (code W Om o) P.carrier P.orderCode O C n t X j χ V J s H R F)
    (g : Generic P G)
    (um : sectionH (extension P G) χ ∈ extension P G)
    (m : T ∈ extension P G) (ts : T ⊆ H) (tr : Relative.Reads H (filterSet P G) R T)
    (pc : Pow M (prod V P.carrier) Y) (eq : V = prod χ χ)
    (oc : OrdinalSet χ) (os : OrdinalSet s) (ix : Injects (prod χ Y) s J)
    (ex : ∃ A ∈ sectionH (extension P G) χ,
      Quality (extension P G) O C n t (sectionH (extension P G) χ) (insert (filterSet P G) X) T j A) :
    let a := indexed W B fm (P := P) d
    let N := extension P G
    a.get G ∈ sectionH N χ ∧ Quality N O C n t (sectionH N χ) (insert (filterSet P G) X) T j (a.get G) := by
  have V₀ := generic_space B g
  have sub := ground_subset_extension P (B.basic.checkFragment P) g
  have gf := filterSet_mem_extension P (B.basic.checkFragment P) g
  have gv (x) : x ∈ filterSet P G ↔ ∃ q ∈ G, x = q.val := by
    rw [filterSet,mem_range]
    exact ⟨fun ⟨q,e⟩ => ⟨q.val,q.property,e.symm⟩,fun ⟨p,h,e⟩ => ⟨⟨p,h⟩,e.symm⟩⟩
  obtain ⟨A,u,w⟩ := ex
  have l : ∃ k ∈ s, Label (extension P G) χ V (filterSet P G) J k A := by
    subst V
    exact labelled B g χm oc pc ix gv u
  obtain ⟨k,ks,a⟩ := l
  obtain ⟨L₁,r,q,l⟩ := Uniformity.minimum oc os ix ⟨k,ks,A,u,a,w⟩
  have hv := vector_names W B P o Om Cm nm tm Xm jm χm Vm Jm sm Hm Rm
  have h := vector_read W B g o Om Cm nm tm Xm jm χm Vm Jm sm Hm Rm
  have val₀ : (indexed W B fm (P := P) d).get G = L₁ := by
    refine value W B tm hv fm d g (V₀.down um r) q.1.1 ?_
    intro i k' z zm
    rw [h]
    have p : Params (extension P G) (args O C n t X j χ V (filterSet P G) J s H R) :=
      (((((((((((((show Params (extension P G) num from fun i => sub (W.down Om (o.mem i))).cons (sub Rm)).cons (sub Hm)).cons (sub sm)).cons (sub Jm)).cons gf).cons (sub Vm)).cons (sub χm)).cons (sub jm)).cons (sub Xm)).cons (sub tm)).cons (sub nm)).cons (sub Cm)).cons (sub Om)
    rw [spec W Om o V₀ (p.cons (sub (W.down tm k'))) zm]
    exact read V₀ um m ts tr l
  exact ⟨val₀.symm ▸ r,val₀.symm ▸ q⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.StationCode
end
