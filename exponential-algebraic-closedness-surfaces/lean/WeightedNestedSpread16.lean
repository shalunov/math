module
public import WeightedNestedInflate16
public import SlabSpread14
@[expose] public section
noncomputable section
open Set AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {A L:Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L] [IsFractionRing A L] {m:ℕ}

/-- After removing one nonzero base denominator the actual entire ideal
equals the displayed principal ideal, not just set-theoretically or on
one selected fibre. All base changes, including at singular complex points
of this principal open, consequently preserve this equation of ideals. -/
theorem spread_principal_laurent (I:Ideal (LaurentOver A m))(fg:I.FG)(f:LaurentOver A m)(fi:f∈I)
    (generic:∀u∈I,mapRingHom (RowZ m) (algebraMap A L) f ∣ mapRingHom (RowZ m) (algebraMap A L) u):
    ∃d:A,d≠0 ∧ let ι:=mapRingHom (RowZ m) (algebraMap A (Localization.Away d))
       I.map ι=Ideal.span {ι f}:=by
  obtain ⟨S,hs⟩:=fg
  have div (i:S):mapRingHom (RowZ m) (algebraMap A L) f ∣ mapRingHom (RowZ m) (algebraMap A L) i.val:=
    generic _ (hs ▸ Ideal.subset_span i.property)
  choose Q eq using div
  obtain ⟨d,nd,φ,inj,comm,P,hP,_⟩:=spread_laurent_family.{0,0,0,0,0} (R:=A) Q
  refine ⟨d,nd,?_⟩
  let ι:=mapRingHom (RowZ m) (algebraMap A (Localization.Away d))
  let θ:=mapRingHom (RowZ m) φ
  have θi:Function.Injective θ:=by
    intro x y eq;ext a;apply inj;exact congrArg (fun z:LaurentRing L m=>z.coeff a) eq
  have read (x:LaurentOver A m):θ (ι x)=mapRingHom (RowZ m) (algebraMap A L) x:=by
    ext a;exact comm _
  apply le_antisymm _ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ fi)))
  apply Ideal.map_le_iff_le_comap.mpr
  rw [←hs];apply Ideal.span_le.mpr;intro u hu
  change ι u∈Ideal.span {ι f}
  apply Ideal.mem_span_singleton.mpr
  let i:S:=⟨u,hu⟩
  exact ⟨P i,θi (by rw [read,map_mul,read,show θ (P i)=Q i from hP i];exact eq i)⟩

theorem principal_base_change {B C:Type} [CommRing B] [CommRing C] {D:Type} [CommRing D]
    (I:Ideal B)(f:B)(ι:B→+*C)(eq:I.map ι=Ideal.span {ι f})(θ:C→+*D):
    I.map (θ.comp ι)=Ideal.span {θ (ι f)}:=by rw [←Ideal.map_map,eq,Ideal.map_span];simp
end EAC.ResultI.Weighted15.Block16
end
