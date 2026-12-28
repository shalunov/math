import IU1772AnchorTable
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Anchor
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem forced_fibers (B : GroundZF M) {v : Vector.{u}} (h : Template M v) (a : Sentence)
    (im : I ∈ M) (xm : X ∈ M) (U : Code P)
    (names : ∀ i ∈ I, ∀ x ∈ X, Names P (v (checkName P i) (checkName P x))) :
    ∃ R ∈ M, ∃ Y ∈ M, ∀ i ∈ I, ∀ x ∈ X, ∃ N : Code P,
      N.raw = fiber R Y (pair i x) ∧ N.raw ⊆ R ∧
      ∀ G : Set P.Conditions, Generic P G → ∀ z,
        z ∈ N.get G ↔ z ∈ U.get G ∧ Holds (extension P G)
          (push z (readArgs P G (v (checkName P i) (checkName P x)))) a := by
  have W := ground_space P B
  obtain ⟨F,fm,f⟩ := check_rows (P := P) B im
  obtain ⟨H,hm,g⟩ := check_rows (P := P) B xm
  obtain ⟨R,r⟩ := pool P B U.inside
  let Y := grid P I X R F H v a
  have ym : Y ∈ M := grid_mem B h a im xm r.1 fm hm
  refine ⟨_,r.1,_,ym,?_⟩
  intro i ie x k
  let Z := fiber R Y (pair i x)
  have m : Z ∈ M := row_mem W r.1 ym (W.pairing (W.down im ie) (W.down xm k))
  have s : Z ⊆ R := fun _ q => (fiber_iff.mp q).1
  have hd := r.hered U.hereditary s
  let w := v (checkName P i) (checkName P x)
  have hw : Names P w := names i ie x k
  have read (z p) : pair z p ∈ Z ↔ pair z p ∈ R ∧ z ∈ M ∧ p ∈ M ∧
      Forces M P.carrier P.orderCode p (push z w) a := grid_read B im xm f g ie k
  refine ⟨⟨Z,m,hd⟩,rfl,s,?_⟩
  intro G gen z
  have e (y : ZFSet.{u}) : push (val P G y) (readArgs P G w) =
      (fun j => val P G (push y w j)) := by funext j; cases j <;> rfl
  change z ∈ val P G Z ↔ z ∈ val P G U.raw ∧ Holds _ (push z (readArgs P G w)) _
  constructor
  · intro l
    refine ⟨r.subset gen s l,?_⟩
    obtain ⟨y,p,q,u,rfl⟩ := (mem_val P G _ _).mp l
    obtain ⟨_,y',_,d⟩ := (read _ _).mp q
    rw [e]
    exact (forcing_truth B gen a (hw.more y' (hereditary_child P hd q))).mpr ⟨p,u,d⟩
  rintro ⟨l,d⟩
  obtain ⟨y,p,q,u,rfl⟩ := (mem_val P G _ _).mp l
  have y' := P.child_mem U.inside q
  have hw' := hw.more y' (hereditary_child P U.hereditary q)
  rw [e] at d
  obtain ⟨l,b,ff⟩ := (forcing_truth B gen a hw').mp d
  obtain ⟨v,hv,le,lk⟩ := gen.directed u b
  exact (mem_val P G _ _).mpr ⟨y,v,(read _ _).mpr ⟨(r.entry y v).mpr ⟨_,q,le⟩,
    y',W.down P.carrier_mem v.property,force_mono B a hw' lk ff⟩,hv,rfl⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Anchor
end
