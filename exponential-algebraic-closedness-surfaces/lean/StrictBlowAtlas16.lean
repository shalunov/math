module
public import StrictBlowCharts16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Newton
variable {d:ℕ}
def Recipe.comp (S T:Recipe d):Recipe d:=match S with
  | .id=>T
  | .branch i j n U=>.branch i j n (U.comp T)
theorem Recipe.comp_map (S T:Recipe d): (S.comp T).map=S.map∘T.map:=by
  induction S with | id=>rfl | branch i j n U ih=>change blowMap i j∘(U.comp T).map=_;rw [ih];rfl
theorem Recipe.comp_order (S T:Recipe d):(S.comp T).order=T.order∘S.order:=by
  induction S with | id=>rfl | branch i j n U ih=>change (U.comp T).order∘liftNat i j=_;rw [ih];rfl

def Covers (L:List (Recipe d)):Prop:=∀x∈cube d,∃T∈L,∃z∈cube d,T.map z=x
def Sorted (a b:Fin d→ℕ):Prop:=a≤b ∨ b≤a
theorem id_cover:Covers [Recipe.id (d:=d)]:=fun x sx=>⟨.id,by simp,x,sx,rfl⟩
theorem sorted_one (a b:Fin d→ℕ):
    ∃L:List (Recipe d),Covers L ∧ ∀T∈L,Sorted (T.order a) (T.order b):=by
  classical
  by_cases e:Sorted a b
  · exact ⟨[.id],id_cover,by intro T h;simpa using (List.mem_singleton.mp h ▸ e)⟩
  have pos:∃i,b i<a i:=by by_contra! h;exact e (.inl h)
  have neg:∃j,a j<b j:=by by_contra! h;exact e (.inr h)
  obtain ⟨i0,pi⟩:=pos;obtain ⟨j0,nj⟩:=neg
  let z:=intRow a-intRow b
  have p0:0<z i0:=by change 0<(a i0:ℤ)-b i0;omega
  have n0:z j0<0:=by change (a j0:ℤ)-b j0<0;omega
  have non:(Finset.univ:Finset (Fin d)).Nonempty:=⟨i0,Finset.mem_univ _⟩
  obtain ⟨i,_,p⟩:=Finset.exists_mem_eq_sup Finset.univ non (fun j=>(z j).toNat)
  obtain ⟨j,_,n⟩:=Finset.exists_mem_eq_sup Finset.univ non (fun j=>(-z j).toNat)
  have pp:0<z i:=by have :=le_high (fun j=>(z j).toNat) i0;change high _=(z i).toNat at p;omega
  have nn:z j<0:=by have :=le_high (fun j=>(-z j).toNat) j0;change high _=(-z j).toNat at n;omega
  have ij:i≠j:=by rintro rfl;omega
  have drop:=extreme_drop z i j pp nn p.symm n.symm
  obtain ⟨L,cl,sl⟩:=sorted_one (liftNat i j a) (liftNat i j b)
  obtain ⟨M,cm,sm⟩:=sorted_one (liftNat j i a) (liftNat j i b)
  let out:=L.map (Recipe.branch i j ij)++M.map (Recipe.branch j i ij.symm)
  refine ⟨out,?_,?_⟩
  · intro x sx;rcases le_total ‖x j‖ ‖x i‖ with v|v
    · obtain ⟨w,sw,eq⟩:=blow_preimage i j ij sx v;obtain ⟨T,h,z,sz,tz⟩:=cl w sw
      exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem h),z,sz,(congrArg (blowMap i j) tz).trans eq⟩
    obtain ⟨w,sw,eq⟩:=blow_preimage j i ij.symm sx v;obtain ⟨T,h,z,sz,tz⟩:=cm w sw
    exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem h),z,sz,(congrArg (blowMap j i) tz).trans eq⟩
  intro T h;rcases List.mem_append.mp h with h|h
  · obtain ⟨U,u,rfl⟩:=List.mem_map.mp h;exact sl U u
  obtain ⟨U,u,rfl⟩:=List.mem_map.mp h;exact sm U u
termination_by cost (intRow a-intRow b)
decreasing_by all_goals rw [lift_signed];first | exact drop.1 | exact drop.2

theorem sorted_many (pairs:List ((Fin d→ℕ) × (Fin d→ℕ))):
    ∃L:List (Recipe d),Covers L ∧ ∀T∈L,∀p∈pairs,Sorted (T.order p.1) (T.order p.2):=by
  classical
  induction pairs with
  | nil=>exact ⟨[.id],id_cover,by simp⟩
  | cons e rest ih=>
    obtain ⟨L,cl,old⟩:=ih
    choose M cm good using fun T:Recipe d=>sorted_one (T.order e.1) (T.order e.2)
    refine ⟨L.flatMap (fun T=>(M T).map T.comp),?_,?_⟩
    · intro x sx;obtain ⟨T,h,w,sw,tw⟩:=cl x sx
      obtain ⟨U,u,z,sz,uz⟩:=cm T w sw
      exact ⟨T.comp U,List.mem_flatMap.mpr ⟨T,h,List.mem_map_of_mem u⟩,z,sz,by rw [Recipe.comp_map,Function.comp_apply,uz,tw]⟩
    intro V h p ep;obtain ⟨T,hT,h'⟩:=List.mem_flatMap.mp h;obtain ⟨U,hu,rfl⟩:=List.mem_map.mp h'
    rw [Recipe.comp_order];rcases List.mem_cons.mp ep with rfl|r
    · exact good T U hu
    exact (old T hT p r).imp (fun le=>U.monotone le) (fun le=>U.monotone le)

end EAC.ResultI.Toric16.Blow
end
