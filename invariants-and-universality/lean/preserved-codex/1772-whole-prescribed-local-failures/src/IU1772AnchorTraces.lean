import IU1772AnchorChoose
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

def TraceBit (P : InternalForcing M) (B : GroundZF M) (F t N z : ZFSet.{u}) :=
  ∃ x ∈ M, ∃ p ∈ M, ∃ l ∈ M, z = pair x p ∧ pair x l ∈ F ∧
    Forces M P.carrier P.orderCode p (push l (push (checkName P t) (fun _ => N)))
      (traceFormula (ground_space P B)).code

theorem trace_grid (P : InternalForcing M) (B : GroundZF M) (ht : t ∈ M)
    (am : A ∈ M) :
    let X := prod (prod t t) P.carrier
    ∃ Y ∈ M, ∀ N : Code P, N.raw ∈ A → heights P B ht N = fiber X Y N.raw := by
  intro X
  have W := ground_space P B
  have tt := W.prod ht ht
  have xm : X ∈ M := W.prod tt P.carrier_mem
  obtain ⟨F,fm,r⟩ := check_rows (P := P) B tt
  have l {y} (m : y ∈ M) :
      More (More (More (More (More (Param M))))) (fun _ => y) :=
    More.old (More.old (More.old (More.old (More.old (Param.const m)))))
  have a : Defin M (Param M) (fun z => split M z (TraceBit P B F t)) := by
    refine .ex (.ex (.conj (.pairIs (More.old More.new) More.new (More.old (More.old Param.arg)))
      (.ex (.ex (.ex (.conj
        (.pairIs (More.old (More.old More.new)) (More.old More.new)
          (More.old (More.old (More.old More.new))))
        (.conj (.edge (More.old (More.old More.new)) More.new (l fm))
          (def_force (v := fun v => push v.1 (push (checkName P t) (fun _ => v.2.2.2.2.1)))
            (traceFormula W).code (l P.carrier_mem) (l P.order_mem)
            (More.old More.new) ?_))))))))
    rintro (_|(_|i))
    · exact More.new
    · exact l (checkName_mem P (B.basic.checkFragment P) ht)
    · exact More.old (More.old (More.old (More.old More.new)))
  obtain ⟨Y,ym,k⟩ := cut P B (W.prod am xm) a
  refine ⟨_,ym,?_⟩
  intro N nm
  apply ZFSet.ext
  intro z
  rw [fiber_iff,k,pair_mem_prod,split_iff]
  constructor
  · intro q
    have m : z ∈ X := rel_sub q
    obtain ⟨x,hx,p,hp,rfl,b⟩ := mem_pairSep.mp q
    have y := W.down tt hx
    exact ⟨m,⟨nm,m⟩,W.down am nm,W.down xm m,x,y,p,P.down P.carrier_mem hp,
      _,checkName_mem P (B.basic.checkFragment P) y,rfl,(r _ hx _).mpr rfl,b⟩
  rintro ⟨m,_,_,_,x,_,p,_,w,_,rfl,d,b⟩
  have q := pair_mem_prod.mp m
  rw [(r x q.1 _).mp d] at b
  exact rel_pair.mpr ⟨q.1,q.2,b⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Anchor
end
