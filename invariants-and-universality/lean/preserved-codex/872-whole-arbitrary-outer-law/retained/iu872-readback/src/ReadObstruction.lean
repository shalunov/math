import ReadRaw

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {I K L f g : V}

theorem large_complement (si : M.Sub I M.N) (sg : ∀ j, M.E j I ↔ j = i)
    (cp : h.PrefixCap M.two h.tape P) :
    ∃ C, h.TapeLarge C ∧ ∀ x, M.E x C → ¬ M.E x P := by
  obtain ⟨C,ec⟩ := h.sep h.tape (fun t => ¬ M.E t P) (by zf_form)
  have one := h.ind.2 _ h.ind.1
  refine ⟨C,⟨_,h.ind.2 _ one,?_⟩,fun _ e => ((ec _).mp e).2⟩
  intro O co
  obtain ⟨Q,cq,pq,oq⟩ := h.cap_pair one cp co
  obtain ⟨U,cu,eu⟩ := h.one_to_square si sg cq
  apply Classical.byContradiction
  intro none
  apply h.full_too_large I _ U _ cu.2
  intro x hx
  obtain ⟨t,ht,it,_⟩ := (h.space_iff.mp hx).2 _ ((sg i).mpr rfl)
  by_cases b : M.E t P
  · exact (eu _).mpr ⟨hx,t,it,pq _ b⟩
  have to' := Classical.byContradiction fun a => none ⟨t,ht,(ec _).mpr ⟨ht,b⟩,a⟩
  exact (eu _).mpr ⟨hx,t,it,oq _ to'⟩

def SingleTest (f g L r t : V) :=
  ∃ u v, M.App f r u ∧ M.App g u v ∧ ¬ M.App L u v ∧ h.ReadsClass v t

theorem single_relation {q : V} (d : h.Degrees D q L)
    (ff : M.IsFun f h.tape D) (fg : M.IsFun g D D) :
    ∃ R, (∀ r t, M.App R r t ↔ M.E r h.tape ∧ M.E t h.tape ∧ h.SingleTest f g L r t) ∧
      ∀ r, M.E r h.tape → (∀ u, M.App f r u → ∀ v, M.App g u v → ¬ M.App L u v) →
        ∃ t, M.E t h.tape ∧ M.App R r t := by
  obtain ⟨R,_,er⟩ := h.graph h.tape h.tape (h.SingleTest f g L)
    (by unfold SingleTest ReadsClass Read Enc IsFun; zf_form)
  refine ⟨R,er,?_⟩
  intro r hr no
  obtain ⟨u,hu,ru,_⟩ := ff.2 _ hr
  obtain ⟨v,hv,uv,_⟩ := fg.2 _ hu
  obtain ⟨t,ht,a⟩ := h.lists_exist d hv
  exact ⟨t,ht,(er _ _).mpr ⟨hr,ht,u,v,ru,uv,no _ ru _ uv,a⟩⟩

structure SingleReading (D q L b f g W F : V) : Prop where
  base : M.E b h.tape
  input : M.IsFun f h.tape D
  joins : ∀ r u, M.App f r u → ∃ t, M.Flattens b r t ∧ M.App q t u
  output : M.IsFun g D D
  diffuse : ∀ v, M.E v D → h.TapeFull (fun r => ∀ u, M.App f r u → ¬ M.App g u v)
  regular : h.TapeLusin W F
  exact_list : ∀ r t, M.App F r t → h.SingleTest f g L r t

def SingleObstruction (D q L : V) :=
  ∃ b f g W F, h.SingleReading D q L b f g W F

end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
noncomputable section
variable {k A G R T D H I a J b q L S U : V}


theorem single_obstruction (d : z.model.Degrees D q L) (bad : z.model.SoloFailure D q L) :
    z.model.SingleObstruction D q L := by
  let h := z.model
  let M := z.ops
  obtain ⟨i,J,a,g,sg,fg,A,miss,diff⟩ := bad
  obtain ⟨b,hb,ib,_⟩ := A.param.2 _ ((sg i).mpr rfl)
  obtain ⟨f,row,joins⟩ := A.row_input sg d ib
  have full := (A.raw_prob sg row _).mp miss
  obtain ⟨P,cp,hit⟩ := full M.two (h.ind.2 _ (h.ind.2 _ h.ind.1))
  obtain ⟨C,big,out⟩ := h.large_complement A.subset sg cp
  obtain ⟨R,er,tot⟩ := h.single_relation d row.1 fg
  obtain ⟨K,H,loc⟩ := z.solovay_local (G:=R) big
    (fun r hr rc => tot r hr (hit r hr (out _ rc)))
  obtain ⟨W,F,reg,each⟩ := z.extend_reading A.subset sg loc (by
    intro x y t n hx hy hn near yt
    obtain ⟨_,ht,u,v,yu,uv,a,b'⟩ := (er _ _).mp yt
    exact (er _ _).mpr ⟨hx,ht,u,v,A.raw_tail sg d row hx hy hn near yu,uv,a,b'⟩)
  exact ⟨b,f,g,W,F,hb,row.1,joins,fg,fun v hv => (A.raw_prob sg row _).mp (diff _ hv),
    reg,fun _ _ e => ((er _ _).mp (each _ _ e)).2.2⟩

end
end IU872.ZF.ZFAD

