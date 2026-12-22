module
public import ECCountGeneratorDisplay16
@[expose] public section
noncomputable section
open Set Algebra Matrix AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {L:Type}[Field L]{k m r n:ℕ}
theorem support_inflate (b:Fin r↪Fin k)(F:LaurentRing L r):
    (inflate b F).coeff.support=F.coeff.support.image (extendRow b):=
  by
    ext i
    simp only [inflate,coset_support (selectRows b).vecMulLinear.toAddMonoidHom 1 F (extend_inj b).injOn,Finset.mem_image]
    rfl
def supportEmbed (b:Fin r↪Fin k)(F:LaurentRing L r):↥F.coeff.support≃↥(inflate b F).coeff.support:=
  Equiv.ofBijective (fun i=>⟨extendRow b i.val,by rw [support_inflate];exact Finset.mem_image_of_mem _ i.property⟩)
    ⟨fun x y e=>Subtype.ext (extend_inj b (congrArg Subtype.val e)),by
      intro i
      have eq:i.val∈F.coeff.support.image (extendRow b):=(support_inflate b F).le i.property
      obtain ⟨a,ha,ae⟩:=Finset.mem_image.mp eq
      exact ⟨⟨a,ha⟩,Subtype.ext ae⟩⟩
theorem embed_comp (b:Fin r↪Fin k)(s:Fin k↪Fin n)(x:Row r):
    extendRow s (extendRow b x)=extendRow (b.trans s) x:=by
  change (x ᵥ* selectRows b) ᵥ* selectRows s=x ᵥ* selectRows (b.trans s)
  rw [Matrix.vecMul_vecMul,select_comp]
theorem minimal_labels (b:Fin r↪Fin k)(s:Fin k↪Fin n)(F:LaurentRing L r)
    (row:Fin m→Row n)(idx:Fin m≃↥(inflate b F).coeff.support)
    (eq:∀i,row i=extendRow s (idx i).val)(full:FullQ (supportDirections F)):
    (∀i,Supported (range (b.trans s)) (row i)) ∧
      Fan.fullSupport (Fan.supportRows (b.trans s) row):=by
  let e:=idx.trans (supportEmbed b F).symm
  have back(i):extendRow b (e i).val=(idx i).val:=
    congrArg Subtype.val ((supportEmbed b F).apply_symm_apply (idx i))
  have e0(i):row i=extendRow (b.trans s) (e i).val:=by
    rw [eq,←back,embed_comp]
  refine ⟨fun i=>e0 i ▸ extend_supported _ _,?_⟩
  have same:Fan.supportRows (b.trans s) row=fun i=>rationalRow (e i).val:=by
    funext i j
    change ((row i ((b.trans s) j):ℤ):ℚ)=_
    rw [e0,extend_read];rfl
  exact same ▸ rational_full _ e full
end EAC.ResultI.Weighted15.Block16
end

