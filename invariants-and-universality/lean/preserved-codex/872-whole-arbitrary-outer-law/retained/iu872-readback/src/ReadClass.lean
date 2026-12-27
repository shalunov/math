import ReadLift

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {L q : V}

/-- A tape listing exactly the representatives of one degree. -/
def ReadsClass (v t : V) := ∃ w, M.IsFun w M.N h.tape ∧ h.Read M.N t w ∧
  ∀ u, M.E u v ↔ ∃ n, M.App w n u

theorem class_list (d : h.Degrees D q L) (hv : M.E v D) :
    ∃ w, M.IsFun w M.N h.tape ∧ ∀ u, M.E u v ↔ ∃ n, M.App w n u := by
  obtain ⟨x,hx,qx⟩ := d.cover.2 _ hv
  have mem := ((d.classes _ _).mp qx).2
  obtain ⟨r,typed,un,cover⟩ := h.match_programs hx
  have xv : M.E x v := (mem x).mpr ⟨hx,(d.kernel _ _ _ _ qx qx).mp rfl⟩
  let p := fun n u => (M.App r n u ∧ M.E u v) ∨
    (¬ (∃ t, M.App r n t ∧ M.E t v)) ∧ u = x
  have tot (n) (_ : M.E n M.N) : ∃ u, M.E u h.tape ∧ p n u ∧ ∀ t, M.E t h.tape → p n t → t = u := by
    by_cases ex : ∃ t, M.App r n t ∧ M.E t v
    · obtain ⟨u,a,b⟩ := ex
      exact ⟨u,((mem _).mp b).1,.inl ⟨a,b⟩,fun _ _ e =>
        un _ _ _ (e.resolve_right fun f => f.1 ⟨u,a,b⟩).1 a⟩
    exact ⟨x,hx,.inr ⟨ex,rfl⟩,fun _ _ e => (e.resolve_left fun f => ex ⟨_,f⟩).2⟩
  obtain ⟨w,fw,ew⟩ := h.function M.N h.tape p (by unfold p; zf_form) tot
  refine ⟨w,fw,?_⟩
  intro u
  constructor
  · intro uv
    obtain ⟨hu,_,e⟩ := (mem _).mp uv
    obtain ⟨n,a⟩ := cover _ (h.partial_tape hu) e
    exact ⟨n,(ew _ _).mpr ⟨(typed _ _ a).1,hu,.inl ⟨a,uv⟩⟩⟩
  · rintro ⟨n,a⟩
    rcases ((ew _ _).mp a).2.2 with f|⟨_,rfl⟩
    · exact f.2
    exact xv

theorem lists_tape (fw : M.IsFun w M.N h.tape) :
    ∃ t, M.E t h.tape ∧ h.Read M.N t w := by
  let p := fun k b => ∃ i j y, M.Enc h.pairTable i j k ∧ M.App w i y ∧ M.App y j b
  have tot (k) (hk : M.E k M.N) : ∃ b, M.E b M.two ∧ p k b ∧ ∀ a, M.E a M.two → p k a → a = b := by
    obtain ⟨i,j,e,un⟩ := h.unpair_total hk
    obtain ⟨hi,hj,_⟩ := (h.pairTable_spec _ _ _).mp e
    obtain ⟨y,hy,iy,uy⟩ := fw.2 _ hi
    obtain ⟨b,hb,jb,ub⟩ := (h.space_iff.mp hy).2 _ hj
    refine ⟨b,hb,⟨i,j,y,e,iy,jb⟩,?_⟩
    rintro a _ ⟨i',j',y',e',iy',ja⟩
    obtain ⟨rfl,rfl⟩ := un _ _ e'
    obtain rfl := uy _ iy'
    exact ub _ ja
  obtain ⟨t,ft,et⟩ := h.function M.N M.two p (by unfold p Enc; zf_form) tot
  refine ⟨t,h.space_iff.mpr ft,?_⟩
  intro i _ y iy j k e b
  have fy := h.space_iff.mp (h.app_mem fw iy).2
  have put (a) (ja : M.App y j a) := (et _ _).mpr
    ⟨((h.pairTable_spec _ _ _).mp e).2.2.1,(h.app_mem fy ja).2,i,j,y,e,iy,ja⟩
  refine ⟨put _,?_⟩
  intro kb
  obtain ⟨a,_,ja,_⟩ := fy.2 _ ((h.pairTable_spec _ _ _).mp e).2.1
  exact h.app_unique ft (put _ ja) kb ▸ ja

theorem lists_exist (d : h.Degrees D q L) (hv : M.E v D) :
    ∃ t, M.E t h.tape ∧ h.ReadsClass v t := by
  obtain ⟨w,fw,exactly⟩ := h.class_list d hv
  obtain ⟨t,ht,r⟩ := h.lists_tape fw
  exact ⟨t,ht,w,fw,r,exactly⟩

end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
noncomputable section
variable {k A G R T D H I a J b q L S U : V}


theorem solovay_local (big : z.model.TapeLarge A)
    (tot : ∀ r, E r z.model.tape → E r A → ∃ t, E t z.model.tape ∧ z.ops.App G r t) :
    ∃ K F, z.model.LocalRead A G K F := by
  obtain ⟨R,rd⟩ := z.model.solovay_reading z.rounds big tot
  obtain ⟨X,W,j,O,pr⟩ := z.reading_pruned rd
  exact z.model.read_local rd pr

end
end IU872.ZF.ZFAD

