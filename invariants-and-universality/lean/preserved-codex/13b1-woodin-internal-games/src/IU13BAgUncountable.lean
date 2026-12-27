import IU13BAgSequence

/-! Choose one piece from a countable internal family, using the
internal union bound on the sets of covered indices. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel Line.Dyad
universe u
variable {M : ZFCModel.{u}} {T P V A : M.obj}

def Hit (M : ZFCModel.{u}) (P V j i : M.obj) :=
  ∃ K H x y, Entry M V j K H ∧ Entry M P i x y ∧ M.mem x K ∧ M.atPair H x y

theorem hit_code (M : ZFCModel.{u}) (p v j i : Nat) :
    M.D (fun s => Hit M (s p) (s v) (s j) (s i)) := by
  unfold Hit
  repeat first | apply D.some | apply D.both | apply entry_code | apply D.atom | apply D.atPair

def SequenceCover (M : ZFCModel.{u}) (T : M.obj) :=
  ∀ P, Prescriptions M P →
    ∃ V B A, M.Map V M.omega B ∧
      (∀ j, M.mem j M.omega → ∃ K H, Entry M V j K H ∧
        Closed M (M.power M.omega) T K ∧ Continuous M (M.power M.omega) T H ∧
        ∀ x, M.mem x K → Eventually M M.omega x → M.app H x = M.empty) ∧
      M.sub A M.omegaOne ∧ ¬ M.AtMost A M.omega ∧
      ∀ i, M.mem i A → ∃ j, M.mem j M.omega ∧ Hit M P V j i

theorem large_piece (big : ¬M.AtMost A M.omega)
    (cover : ∀ i, M.mem i A → ∃ j, M.mem j M.omega ∧ Hit M P V j i) :
    ∃ j U, M.mem j M.omega ∧ ¬M.AtMost U M.omega ∧
      ∀ i, M.mem i U ↔ M.mem i A ∧ Hit M P V j i := by
  obtain ⟨R,r⟩ := M.relate M.omega A (push P (M.env V))
    (fun s => Hit M (s 2) (s 3) (s 0) (s 1)) (hit_code M 5 6 0 1)
  change M.Rel M.omega A R (Hit M P V) at r
  apply Classical.byContradiction
  intro no
  apply big
  apply cover_bound (r := R) ⟨M.omega_card,.inl rfl⟩ (M.refl_bound M.omega)
  · intro i hi
    obtain ⟨j,hj,g⟩ := cover i hi
    exact ⟨j,hj,(r.2 _ _ hj hi).mpr g⟩
  · intro j hj U u
    exact Classical.byContradiction fun b => no ⟨j,U,hj,b,
      fun i => (u i).trans (and_congr_right fun hi => r.2 j i hj hi)⟩

theorem SequenceCover.one (seq : SequenceCover M T) (h : Prescriptions M P) :
    ∃ K H U, Closed M (M.power M.omega) T K ∧ Continuous M (M.power M.omega) T H ∧
      (∀ x, M.mem x K → Eventually M M.omega x → M.app H x = M.empty) ∧
      ¬ M.AtMost U M.omega ∧
      ∀ i, M.mem i U → ∃ x y, Entry M P i x y ∧ M.mem x K ∧ M.atPair H x y := by
  obtain ⟨V,_,_,m,val,_,big,cover⟩ := seq P h
  obtain ⟨j,U,hj,n,c⟩ := large_piece big cover
  obtain ⟨K,H,p,k,t,z⟩ := val j hj
  refine ⟨K,H,U,k,t,z,n,fun i hi => ?_⟩
  obtain ⟨_,K',H',x,y,q,a,b,d⟩ := (c _).mp hi
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((map_at m p).symm.trans (map_at m q))
  exact ⟨x,y,a,b,d⟩

end IU13B.ModelBT.Wadge.Rank
