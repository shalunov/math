import IU13B1Homogeneous

/-! Generate the ultrafilter as an actual set by Separation. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}} {k U d A B I R : M.obj}

theorem generate (h : Base M k U) (t : Homogeneous M k U)
    (w : M.mem M.omega k) :
    ∃ W, Ultra M k W ∧ ∀ X, M.mem X W ↔
      M.sub X k ∧ ∃ Y, M.mem Y U ∧ M.sub Y X := by
  obtain ⟨W,p⟩ := M.cut (M.power k) (M.env U)
    (fun s => ∃ Y, M.mem Y (s 1) ∧ M.sub Y (s 0)) (by int16410)
  have e (X) : M.mem X W ↔ M.sub X k ∧ ∃ Y, M.mem Y U ∧ M.sub Y X := by
    rw [p,M.laws.power_spec]
    exact Iff.rfl
  have up (X) (hx : M.mem X U) : M.mem X W :=
    (e _).mpr ⟨h.sets _ hx,X,hx,fun _ u => u⟩
  obtain ⟨A,hA⟩ := h.nonempty
  refine ⟨W,⟨⟨⟨A,up _ hA⟩,fun _ q => ((e _).mp q).1,?_,?_⟩,?_,?_,?_⟩,e⟩
  · intro X hx x
    obtain ⟨_,Y,v,l⟩ := (e _).mp hx
    obtain ⟨y,m,d⟩ := h.free Y v x
    exact ⟨y,l _ m,d⟩
  · intro X Y hx hy
    obtain ⟨_,P,b,c⟩ := (e _).mp hx
    obtain ⟨_,Q,d,f⟩ := (e _).mp hy
    obtain ⟨Z,m,r,s⟩ := h.inter P Q b d
    exact ⟨Z,up _ m,fun _ j => c _ (r _ j),fun _ j => f _ (s _ j)⟩
  · intro X Y hx sub l
    obtain ⟨_,P,b,c⟩ := (e _).mp hx
    exact (e _).mpr ⟨l,P,b,fun _ j => sub _ (c _ j)⟩
  · intro X xk
    obtain ⟨R,r⟩ := M.relate M.omega k (M.env X)
      (fun s => M.mem (s 1) (s 2)) (by int16410)
    change M.Rel M.omega k R (fun _ y => M.mem y X) at r
    obtain ⟨Y,v,f⟩ := t M.omega w R
    obtain ⟨z,hz,_⟩ := h.free _ v M.empty
    have eq (y) (hy : M.mem y Y) : M.mem y X ↔ M.mem z X := by
      have s := M.laws.infinity.1.1
      exact (r.2 _ _ s (h.sets _ v _ hy)).symm.trans ((f _ s _ _ hy hz).trans (r.2 _ _ s (h.sets _ v _ hz)))
    rcases Classical.em (M.mem z X) with d|d
    · exact .inl ((e _).mpr ⟨xk,Y,v,fun y hy => (eq y hy).mpr d⟩)
    · exact .inr ⟨Y,up _ v,fun y hy a => d ((eq y hy).mp a)⟩
  · intro d f hd m
    obtain ⟨R,r⟩ := M.relate d k (M.env f)
      (fun s => ∃ Z, M.atPair (s 2) (s 0) Z ∧ M.mem (s 1) Z) (by int16410)
    change M.Rel d k R (fun i x => ∃ Z, M.atPair f i Z ∧ M.mem x Z) at r
    obtain ⟨Y,v,s⟩ := t d hd R
    refine ⟨Y,up _ v,?_⟩
    intro i hi y hy
    obtain ⟨_,X,hx,sub⟩ := (e _).mp (m.2 i hi).1
    obtain ⟨Z,l,a,b⟩ := h.inter _ _ hx v
    obtain ⟨z,hz,_⟩ := h.free _ l M.empty
    have j := (r.2 i z hi (h.sets _ l _ hz)).mpr ⟨_,(m.2 _ hi).2,sub _ (a _ hz)⟩
    obtain ⟨T,u,q⟩ := (r.2 i y hi (h.sets _ v _ hy)).mp ((s _ hi _ _ (b _ hz) hy).mp j)
    rw [map_at m u]
    exact q

theorem measurable_of_base (h : Base M k U) (t : Homogeneous M k U)
    (o : M.Ordinal k) (w : M.mem M.omega k) : Measurable M k := by
  obtain ⟨W,v,_⟩ := generate h t w
  exact ⟨no_collapse h t o,w,W,v⟩

end IU13B1.Large
