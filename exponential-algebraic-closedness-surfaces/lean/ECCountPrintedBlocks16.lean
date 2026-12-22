module
public import ECCountMinimalNewton16
@[expose] public section
noncomputable section
open Set Algebra Matrix AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type}[Field K][Algebra ℂ K]{n k m r:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
def CompleteBlock {Y:Set (Point n)}{S T:Set (Fin n)}(Z:BlockEquation Y S T)(e:Fin m↪Fin n):Prop:=
    Nonempty (Fin Z.m) ∧(∀i,Supported (range e) (Z.row i)) ∧Fan.fullSupport (Fan.supportRows e Z.row)

theorem printed_slow (hq:Generic V q)(hc:ClosedG V)(U H:Rows n n)(rt:U*H=1)(lt:H*U=1)
    (s:Fin k↪Fin n)(b:Fin r↪Fin k)(A0:Rows 0 n)(eqA:selectRows (emptySlot n)*U=A0)
    (S T:Set (Fin n))(eqS:range s=S)(eqT:range (emptySlot n)=T)
    (F:LaurentRing (slowField q A0) r)(nz:F≠0)(full:FullQ (supportDirections F))
    (z:relativeEval hq hc A0 (selectRows s*U) (inflate b F)=0)
    (P:PhysicalGenerator hq hc A0 (selectRows s*U) (inflate b F)):
    ∃Z:BlockEquation (pairMap U '' V) S T,CompleteBlock Z (b.trans s) ∧
      ∀p:Point n,Torus p.2→blockRead Z (pairMap U p)=physicalCut A0 (selectRows s*U) P.eqn p:=by
  subst A0;subst S;subst T
  obtain ⟨Z,read⟩:=generator_display hc hq U H rt lt (emptySlot n) (selectRows s) (range s)
    (extend_inj s) (extend_supported s) (inflate b F) z P
  obtain ⟨a,ha⟩:=support_ne nz
  let idx:=Z.labels.symm (supportEmbed b F ⟨a,ha⟩)
  exact ⟨Z.data,⟨⟨idx⟩,minimal_labels b s F Z.data.row Z.labels Z.support_eq full⟩,read⟩

theorem printed_fast (hq:Generic V q)(hc:ClosedG V)(U H:Rows n n)(rt:U*H=1)(lt:H*U=1)
    (s:Fin k↪Fin n)(g:Fin m↪Fin n)(eg:range g=(range s)ᶜ)
    (F:LaurentRing (slowField q (selectRows s*U)) m)(nz:F≠0)(full:FullQ (supportDirections F))
    (z:relativeEval hq hc (selectRows s*U) (selectRows g*U) F=0)
    (P:PhysicalGenerator hq hc (selectRows s*U) (selectRows g*U) F):
    ∃Z:BlockEquation (pairMap U '' V) (range s)ᶜ (range s),CompleteBlock Z g ∧
      ∀p:Point n,Torus p.2→blockRead Z (pairMap U p)=physicalCut (selectRows s*U) (selectRows g*U) P.eqn p:=by
  obtain ⟨Z,read⟩:=generator_display hc hq U H rt lt s (selectRows g) (range s)ᶜ (extend_inj g)
    (fun t=>eg ▸ extend_supported g t) F z P
  obtain ⟨a,ha⟩:=support_ne nz
  refine ⟨Z.data,⟨⟨Z.labels.symm ⟨a,ha⟩⟩,fun i=>Z.support_eq i ▸ extend_supported g _,?_⟩,read⟩
  have eqr:Fan.supportRows g Z.data.row=fun i=>rationalRow (Z.labels i).val:=by
    funext i j;change ((Z.data.row i (g j):ℤ):ℚ)=_
    rw [Z.support_eq];exact congrArg (fun t:ℤ=>(t:ℚ)) (extend_read _ _ j)
  exact eqr ▸ rational_full _ Z.labels full
end EAC.ResultI.Weighted15.Block16
end
