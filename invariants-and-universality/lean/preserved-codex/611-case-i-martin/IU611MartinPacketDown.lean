import IU611MartinCodedRelation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


section
variable (ht : M.isTrans t)
variable {U D' B' L' F' G X Y W : (model ht).obj}

theorem ordinalsDown (h : Ordinals M ((inc ht).up U)) : Ordinals (model ht) U :=
  fun i m => (innerOrdinalIff ht i).mp (h _ ((inc ht).mem.mpr m))

theorem tagDown (h : Tag M ((inc ht).up X) ((inc ht).up Y) ((inc ht).up W)) :
    Tag (model ht) X Y W := by
  let j := inc ht
  let N := model ht
  haveI : ZF N := modelZF ht
  intro i
  rw [←j.mem,h]
  constructor
  · rintro (⟨a,m,e⟩|⟨a,m,e⟩)
    · obtain ⟨k,p,rfl⟩ := (j.members _ X).mp m
      exact .inl ⟨_,p,encodeDown ht N.empty k i e⟩
    obtain ⟨k,p,rfl⟩ := (j.members _ Y).mp m
    exact .inr ⟨_,p,encodeDown ht N.one k i e⟩
  rintro (⟨a,m,e⟩|⟨a,m,e⟩)
  · exact .inl ⟨_,j.mem.mpr m,encodeUp j e⟩
  exact .inr ⟨_,j.mem.mpr m,encodeUp j e⟩

theorem archiveDown (h : ExactArchive M ((inc ht).up U) ((inc ht).up X)) :
    ExactArchive (model ht) U X := by
  let j := inc ht
  let N := model ht
  haveI : ZF N := modelZF ht
  have sol (i) (m : N.mem i U) : ∃ y, Interpret N i y ∧ Interpret M (j.up i) (j.up y) := by
    obtain ⟨_,k⟩ := h.2 _ (j.mem.mpr m)
    obtain ⟨_,_,e,rfl,p⟩ := interpretDown ht k
    obtain rfl := j.injective e
    exact ⟨_,p,k⟩
  refine ⟨⟨ordinalsDown ht h.1.1,fun x => ?_⟩,fun i m => ?_⟩
  · rw [←j.mem,h.1.2]
    constructor
    · rintro ⟨_,m,k⟩
      obtain ⟨i,p,rfl⟩ := (j.members _ U).mp m
      obtain ⟨_,l,w⟩ := sol _ p
      obtain rfl := j.injective (k.unique w)
      exact ⟨_,p,l⟩
    rintro ⟨i,p,k⟩
    obtain ⟨_,l,w⟩ := sol _ p
    obtain rfl := k.unique l
    exact ⟨_,j.mem.mpr p,w⟩
  obtain ⟨_,k,_⟩ := sol _ m
  exact ⟨_,k⟩

theorem packetDown (o : M.Ordinal ((inc ht).up D')) (p : Packet M ((inc ht).up U)
    ((inc ht).up D') ((inc ht).up B') ((inc ht).up L') ((inc ht).up F') ((inc ht).up G)) :
    Packet (model ht) U D' B' L' F' G := by
  let N := model ht
  obtain ⟨i,j,k,m,x,y,w,e,f,g,h,a,b,q,l⟩ := p
  obtain ⟨_,hw⟩ := tagsInside ht U.property l (fun _ e => memberOrd o e) q.ord
  obtain ⟨hx,hy⟩ := tagsInside ht hw q a.ord b.ord
  obtain ⟨hi,hj⟩ := tagsInside ht hx a e.1.1 f.1.1
  obtain ⟨hk,hm⟩ := tagsInside ht hy b g.1.1 h.1.1
  exact ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨m,hm⟩,⟨x,hx⟩,⟨y,hy⟩,⟨w,hw⟩,
    archiveDown ht e,archiveDown ht f,archiveDown ht g,archiveDown ht h,
    tagDown ht a,tagDown ht b,tagDown ht q,tagDown ht l⟩
end

end IU611.Martin
