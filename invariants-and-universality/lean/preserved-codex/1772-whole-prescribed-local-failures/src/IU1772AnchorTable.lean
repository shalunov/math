import IU1772AnchorGrid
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

def grid (P : InternalForcing M) (I X R F H : ZFSet.{u}) (v : Vector.{u}) (a : Sentence) :=
  pairSep (Cell P F H v a) (prod I X) R

theorem grid_mem (B : GroundZF M) {v : Vector.{u}} (h : Template M v) (a : Sentence)
    (im : I ∈ M) (xm : X ∈ M) (rm : R ∈ M) (fm : F ∈ M) (hm : H ∈ M) :
    grid P I X R F H v a ∈ M := by
  have W := ground_space P B
  have d : Defin M (Param M) (fun z => split M z (Cell P F H v a)) :=
    .ex (.ex (.conj (.pairIs (More.old More.new) More.new (More.old (More.old Param.arg)))
      (cell_test h a (fun m => More.old (More.old (Param.const m))) (More.old More.new) More.new fm hm)))
  obtain ⟨Y,ym,k⟩ := cut P B (W.prod (W.prod im xm) rm) d
  suffices Y = grid P I X R F H v a by rwa [← this]
  apply ZFSet.ext
  intro z
  rw [k]
  constructor
  · rintro ⟨sub,x,_,y,_,rfl,s⟩
    exact rel_pair.mpr ⟨(pair_mem_prod.mp sub).1,(pair_mem_prod.mp sub).2,s⟩
  intro q
  obtain ⟨x,p,y,l,rfl,m⟩ := mem_pairSep.mp q
  exact ⟨pair_mem_prod.mpr ⟨p,l⟩,split_iff.mpr ⟨W.down (W.prod im xm) p,W.down rm l,m⟩⟩

def CheckRows (P : InternalForcing M) (I F : ZFSet.{u}) :=
  ∀ i ∈ I, ∀ x, pair i x ∈ F ↔ x = checkName P i

theorem check_rows (B : GroundZF M) (im : I ∈ M) :
    ∃ F ∈ M, CheckRows P I F := by
  have m := B.basic.checkFragment P
  obtain ⟨F,fm,k⟩ := checkGraph P m im
  have d := CheckFormula.correct P m.toGroundBase k.1
  have ex := (CheckFormula.entry P d (CheckFormula.canonical P m.toGroundBase k)).2.2
  refine ⟨_,fm,fun i l x => ⟨fun p => (CheckFormula.entry P d p).1,?_⟩⟩
  exact fun eq => eq.symm ▸ ex i l

theorem row_mem (W : Space M) (rm : R ∈ M) (ym : Y ∈ M) (km : K ∈ M) :
    fiber R Y K ∈ M :=
  sep_mem W rm (two km ym) _ (Test.edge W (parameter (two km ym) 0)
    input (parameter (two km ym) 1))

theorem grid_read (B : GroundZF M) (im : I ∈ M) (xm : X ∈ M)
    (f : CheckRows P I F) (g : CheckRows P X H) (ie : i ∈ I) (k : K ∈ X)
    {v : Vector.{u}} {a : Sentence} :
    pair x p ∈ fiber R (grid P I X R F H v a) (pair i K) ↔ pair x p ∈ R ∧
      x ∈ M ∧ p ∈ M ∧ Forces M P.carrier P.orderCode p
        (push x (v (checkName P i) (checkName P K))) a := by
  rw [fiber_iff,grid,rel_pair]
  constructor
  · rintro ⟨m,_,_,j,_,y,_,u,_,w,_,e,l,r,z,_,q,_,b,s⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp b
    rw [(f _ ie _).mp l,(g _ k _).mp r] at s
    exact ⟨m,by assumption,by assumption,s⟩
  · rintro ⟨m,hx,hp,s⟩
    have a₁ := P.down im ie
    have a₂ := P.down xm k
    have l := B.basic.checkFragment P
    exact ⟨m,pair_mem_prod.mpr ⟨ie,k⟩,m,_,a₁,_,a₂,_,checkName_mem P l a₁,
      _,checkName_mem P l a₂,rfl,(f _ ie _).mpr rfl,(g _ k _).mpr rfl,x,hx,p,hp,rfl,s⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Anchor
end
