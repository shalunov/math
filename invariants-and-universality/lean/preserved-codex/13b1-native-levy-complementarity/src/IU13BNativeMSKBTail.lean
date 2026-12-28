import IU13BNativeMSKBStabilize

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
variable {M : ZFCModel.{0}}

def EventuallyPrefix (M : ZFCModel.{0}) (ω H n w : M.obj) :=
  SupportMap M w n ω ∧ ∃ N, M.mem N ω ∧ ∀ j, M.mem j ω →
  (j = N ∨ M.mem N j) → ∀ a, M.atPair H j a → M.sub w a

theorem kb_eventual_prefix_step {F Q H n w : M.obj} (wf : words M F) (sub : M.sub Q F)
    (hH : M.Map H M.omega Q) (nw : M.mem n M.omega)
    (desc : ∀ i j, M.mem j M.omega → M.mem i j → KBLtWord M (M.app H j) (M.app H i))
    (p : EventuallyPrefix M M.omega H n w) :
    ∃ t, EventuallyPrefix M M.omega H (M.succ n) t := by
  obtain ⟨wm,N,Nw,pN⟩ := p
  have mw := supportMap_iff.mp wm
  let L := M.succ N
  have Lw : M.mem L M.omega := M.laws.infinity.1.2 _ Nw
  have Nl : M.mem N L := (M.mem_succ _ _).mpr (.inr rfl)
  have later j (jw : M.mem j M.omega) (q : j = L ∨ M.mem L j) : M.mem N j :=
    q.elim (fun e => e.symm ▸ Nl) (fun Lj => M.omega_ord.2.1 _ jw _ Lj _ Nl)
  have shape j (jw : M.mem j M.omega) (q : j = L ∨ M.mem L j) :
      ∃ i, M.mem i M.omega ∧ M.Map (M.app H j) i M.omega ∧
        M.mem n i ∧ M.sub w (M.app H j) := by
    obtain ⟨i,iw,im⟩ := (wf _).mp (sub _ (hH.2 _ jw).1)
    obtain ⟨k,kw,km⟩ := (wf _).mp (sub _ (hH.2 _ Nw).1)
    have Nj := later _ jw q
    have wj := pN _ jw (.inr Nj) _ (hH.2 _ jw).2
    have wN := pN _ Nw (.inl rfl) _ (hH.2 _ Nw).2
    exact ⟨i,iw,im,kb_common_prefix_has_next nw iw kw im km mw wj wN (desc _ _ jw Nj),wj⟩
  obtain ⟨D,hD⟩ := M.cut M.omega (push M.omega (push L (push H (M.env n))))
    (fun s => ∃ j a, M.mem j (s 1) ∧ (j = s 2 ∨ M.mem (s 2) j) ∧
      M.atPair (s 3) j a ∧ M.atPair a (s 4) (s 0)) (by sets16410)
  change ∀ d, M.mem d D ↔ M.mem d M.omega ∧ ∃ j a, M.mem j M.omega ∧
    (j = L ∨ M.mem L j) ∧ M.atPair H j a ∧ M.atPair a n d at hD
  obtain ⟨i,_,am,ni,_⟩ := shape _ Lw (.inl rfl)
  have nz := (hD _).mpr ⟨(am.2 _ ni).1,L,_,Lw,.inl rfl,(hH.2 _ Lw).2,(am.2 _ ni).2⟩
  obtain ⟨d,dD,min⟩ := M.laws.foundation _ (nonempty_set nz)
  obtain ⟨dw,j,a,jw,Lj,Hj,ad⟩ := (hD _).mp dD
  have Lj' := shape _ jw Lj
  obtain ⟨z,zw,ma,nz,wa⟩ := Lj'
  have ea := map_at hH Hj
  change M.app H j = a at ea
  rw [←ea] at ad
  have ded := map_at ma ad
  obtain ⟨t,tm,ap⟩ := appendAt_exists mw dw
  refine ⟨t,supportMap_iff.mpr tm,j,jw,fun l lw jl c pc => ?_⟩
  have lL : l = L ∨ M.mem L l := by
    rcases jl with rfl|jl
    · exact Lj
    · exact .inr (Lj.elim (fun e => e ▸ jl) (fun e => (M.omega_ord.2.1 _ lw) _ jl _ e))
  obtain ⟨z',z'w,mc,nc,wc⟩ := shape _ lw lL
  have e' : M.app (M.app H l) n = d := by
    rcases jl with rfl|jl
    · exact ded
    · rcases kb_next_nonincrease nw z'w zw mc ma mw nc nz wc wa (desc _ _ lw jl) with e|e
      · exact e.trans ded
      · rw [ded] at e
        exact (min _ e ((hD _).mpr ⟨(mc.2 _ nc).1,_,_,lw,lL,(hH.2 _ lw).2,(mc.2 _ nc).2⟩)).elim
  exact map_at hH pc ▸ word_append_subset mc mw tm wc nc ap e'

end IU13B1.Large
