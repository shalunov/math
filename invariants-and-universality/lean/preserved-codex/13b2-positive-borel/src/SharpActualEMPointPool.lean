import SharpActualEMPointWitness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- One power set bounds all type witnesses at once. The ambient
literal syntax has the same rooted codes for every mark and cap. -/
theorem sharp_actual_em_type_pool (V : ZFCModel.{0}) :
    ∃ D, ∀ B U C E S g σ, sharpEMTicketFrame V B U C E S →
      typeTruth V C S g σ → V.mem σ D := by
  obtain ⟨P,C,_,prod,_,codes,_,_⟩ :=
    sharp_grammar_decoder V V.omega (sharpChildrenTags V) (sharpLiteralMasks V)
  refine ⟨V.power C,?_⟩
  rintro B U C₀ E S g σ ⟨J,Q,syn,_,rfl,_,_⟩ ty
  have eq : Q = P := V.laws.ext _ _ fun z => (syn.1 z).trans (prod z).symm
  subst Q
  have same : J.C = C := V.laws.ext _ _ fun c => (syn.2.1 c).trans (codes c).symm
  apply (V.laws.power_spec _ _).mpr
  exact fun c h => same ▸ ((ty c).mp h).1

theorem sharp_actual_em_point_pool (V : ZFCModel.{0}) :
    ∃ D, ∀ B γ σ i, sharpEMPoint V B (V.ordered γ σ) i → V.mem σ D := by
  obtain ⟨D,bound⟩ := sharp_actual_em_type_pool V
  refine ⟨D,?_⟩
  rintro B γ σ i ⟨_,_,_,_,_,_,_,_,_,e,_,_,_,frame,_,ty⟩
  obtain ⟨_,rfl⟩ := ordered_inj (M := V) e
  exact bound _ _ _ _ _ _ _ frame ty

/-- Starting a block strictly above k gives a point there. The type
is read at the actual cap supplied by the omega entry of that block. -/
theorem sharp_actual_em_many_points {V : ZFCModel.{0}} {B γ : V.obj} {J : V.obj → Prop}
    (og : V.Ordinal γ) (bg : V.sub B γ)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) γ)
    (k : V.obj) (ok : V.Ordinal k) :
    ∃ σ i, J i ∧ V.mem k i ∧ sharpEMPoint V B (V.ordered γ σ) i := by
  obtain ⟨F,_,fm,h,inc⟩ := tail.blocks (V.succ V.omega) k (sharp_em_succ_ordinal V.omega_ord) ok
  obtain ⟨σ,point⟩ := sharp_actual_em_point_of_block og bg fm
    (fun _ hn => tail.ord _ (h _ hn).1) inc
  have two := h _ ((V.mem_succ _ _).mpr (.inl (emCompiler_sharp_tag_natural V 2)))
  exact ⟨σ,_,two.1,two.2,point⟩

end IU13B2.Dyadic.InternalTree.Loom
