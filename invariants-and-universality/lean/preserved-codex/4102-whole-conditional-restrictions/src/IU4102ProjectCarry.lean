import IU4102PreparedSplitCarry
import IU4102ProjectLabels

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) {i U T f p q : M.obj} {mult : Prop}

def Carried (i U T f g : M.obj) : Prop :=
  ∀ m n b c, IU4102.rel U i m b → IU4102.rel T i n c → (IU4102.val g b c ↔ IU4102.val f m n)

theorem carry_map (ia : M.mem i s.P.a) (u : TreeAction M.omega s.P.a s.L s.W U)
    (t : TreeAction M.omega s.P.a s.L s.W T) (gf : IU4103.maps f M.omega M.omega) :
    ∃ g, IU4103.maps g M.omega M.omega ∧ Carried i U T f g := by
  obtain ⟨R,act,rev⟩ := u.inverse s.P.H
  obtain ⟨r,ir⟩ := IU4103.total act.family ia
  obtain ⟨v,iv⟩ := IU4103.total t.family ia
  have gr := (IU4103.typed act.family ir).2.1
  have gv := (IU4103.typed t.family iv).2.1
  obtain ⟨h,gh,rh⟩ := payloadCompose s.P.H gr gf
  obtain ⟨g,gg,rg⟩ := payloadCompose s.P.H gh gv
  refine ⟨g,gg,?_⟩
  intro m n b c mb nc
  have bm := (act.readAt ir).mp ((rev i b m).mpr mb)
  have cv := (t.readAt iv).mp nc
  rw [rg]
  constructor
  · rintro ⟨l,bl,lc⟩
    obtain ⟨m',bm',ml⟩ := (rh _ _).mp bl
    cases IU4103.unique gr bm bm'
    cases t.distinct nc ⟨v,iv,lc⟩
    exact ml
  exact fun mn => ⟨n,(rh _ _).mpr ⟨m,bm,mn⟩,cv⟩

theorem carry_injective (ia : M.mem i s.P.a) (u : TreeAction M.omega s.P.a s.L s.W U)
    (t : TreeAction M.omega s.P.a s.L s.W T)
    (gq : IU4103.maps q M.omega M.omega) (move : Carried i U T p q) (pi : IU4101.inj p) :
    IU4101.inj q := by
  intro b d c bc dc
  obtain ⟨m,mb⟩ := u.ontoAt ia (IU4103.typed gq bc).1
  obtain ⟨n,nd⟩ := u.ontoAt ia (IU4103.typed gq dc).1
  obtain ⟨l,lc⟩ := t.ontoAt ia (IU4103.typed gq bc).2
  cases pi _ _ _ ((move _ _ _ _ mb lc).mp bc) ((move _ _ _ _ nd lc).mp dc)
  exact u.single mb nd

theorem carry_classes (ia : M.mem i s.P.a) (per : TreeAction M.omega s.P.a s.L s.W U)
    (lab : ClassLabels M.omega s.P.a s.L s.W i p mult) :
    ∃ q, ClassLabels M.omega s.P.a s.L s.W i q mult ∧ Carried i U U p q := by
  obtain ⟨q,gq,move⟩ := carry_map s ia per per lab.labels
  refine ⟨q,⟨gq,?_,?_,fun no => carry_injective s ia per per gq move (lab.unique no),?_⟩,move⟩
  · intro c cw
    obtain ⟨n,nc⟩ := per.ontoAt ia cw
    obtain ⟨m,mn⟩ := lab.covers n (per.types nc).2.1
    obtain ⟨b,mb⟩ := per.defined ia (IU4103.typed lab.labels mn).1
    exact ⟨b,(move _ _ _ _ mb nc).mpr mn⟩
  · intro b c bc
    obtain ⟨m,mb⟩ := per.ontoAt ia (IU4103.typed gq bc).1
    obtain ⟨n,nc⟩ := per.ontoAt ia (IU4103.typed gq bc).2
    exact (per.siblingsIff s.P.H s.trees mb nc).mp
      (lab.parent _ _ ((move _ _ _ _ mb nc).mp bc))
  intro yes c cw
  obtain ⟨n,nc⟩ := per.ontoAt ia cw
  obtain ⟨j,gj,ji⟩ := lab.many yes n (per.types nc).2.1
  have old : IU4102.emb (IU4102.el M.omega) (fun l =>
      InFibre M.omega s.P.a s.L s.W i n l ∧ IU4102.val p l n) := by
    refine ⟨j,IU4101.retype gj ?_,ji⟩
    intro _ l pl
    have ln := (IU4103.typed gj pl).2
    exact ⟨⟨(IU4103.typed lab.labels ln).1,(lab.parent _ _ ln).symm⟩,ln⟩
  obtain ⟨k,gk,ki⟩ := carry_embedding s per nc (Q:=fun b => IU4102.val q b c)
    (fun _ _ mb => (move _ _ _ _ mb nc).mpr) old
  exact ⟨k,IU4101.retype gk (fun _ _ v => (IU4103.typed gk v).2.2),ki⟩

theorem carry_group (ia : M.mem i s.P.a) (per : TreeAction M.omega s.P.a s.L s.W U)
    (lp : ClassLabels M.omega s.P.a s.L s.W i p mult)
    (lq : ClassLabels M.omega s.P.a s.L s.W i q mult) (move : Carried i U U p q)
    {m n b c : M.obj} (mb : IU4102.rel U i m b) (nc : IU4102.rel U i n c) :
    InGroup q b c ↔ InGroup p m n := by
  constructor
  · rintro ⟨y,by',cy⟩
    obtain ⟨x,xy⟩ := per.ontoAt ia (IU4103.typed lq.labels by').2
    exact ⟨x,(move _ _ _ _ mb xy).mp by',(move _ _ _ _ nc xy).mp cy⟩
  rintro ⟨x,mx,nx⟩
  obtain ⟨y,xy⟩ := per.defined ia (IU4103.typed lp.labels mx).2
  exact ⟨y,(move _ _ _ _ mb xy).mpr mx,(move _ _ _ _ nc xy).mpr nx⟩

#print axioms carry_map
#print axioms carry_classes
#print axioms carry_group

end IU4102PreparedSplit
