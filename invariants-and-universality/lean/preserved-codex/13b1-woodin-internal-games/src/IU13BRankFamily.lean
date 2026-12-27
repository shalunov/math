import IU13BRankTree

/-! Choose an injection and its tree simultaneously for every internal
countable ordinal. No external sequence of countable codes occurs. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}

structure family (M : ZFCModel.{u}) (d E H : M.obj) : Prop where
  maps : ∃ U, M.Map E M.omegaOne U
  reals : M.Map H M.omegaOne (M.power M.omega)
  digits : ∀ α, M.mem α M.omegaOne → M.Map (M.app E α) α M.omega
  unique : ∀ α, M.mem α M.omegaOne → M.InjOn (M.app E α) α
  test : ∀ α, M.mem α M.omegaOne → tree M d (M.app E α) (M.app H α)

theorem codes (m : M.Map d F M.omega) : ∃ E H, family M d E H := by
  obtain ⟨P,p⟩ := M.cartesian M.omegaOne M.omega
  obtain ⟨R,r⟩ := M.relate M.omegaOne (M.power P) (M.env M.omega)
    (fun s => M.Map (s 1) (s 0) (s 2) ∧ M.InjOn (s 1) (s 0)) (by sets16410)
  change M.Rel M.omegaOne (M.power P) R (fun α e => M.Map e α M.omega ∧ M.InjOn e α) at r
  obtain ⟨E,h,k⟩ := select r (fun α hα => by
    obtain ⟨e,w,j⟩ := below_one hα
    refine ⟨e,(M.laws.power_spec _ _).mpr ?_,w,j⟩
    intro t ht
    obtain ⟨β,hβ,l⟩ := w.1 t ht
    exact (p _).mpr ⟨_,_,(first M).1.1.1 _ hα _ hβ,(w.2 _ hβ).1,l⟩)
  obtain ⟨T,t⟩ := M.relate M.omegaOne (M.power M.omega) (push E (M.env d))
    (fun s => ∃ e, M.atPair (s 2) (s 0) e ∧ tree M (s 3) e (s 1))
    (by unfold tree descending; int16410)
  change M.Rel M.omegaOne (M.power M.omega) T (fun α x => ∃ e, M.atPair E α e ∧ tree M d e x) at t
  obtain ⟨H,u,l⟩ := select t (fun α hα => by
    obtain ⟨x,q⟩ := M.cut M.omega (push d (M.env (M.app E α)))
      (fun s => ∃ a, M.atPair (s 1) a (s 0) ∧ descending M (s 2) a)
      (by unfold descending; int16410)
    refine ⟨x,(M.laws.power_spec _ _).mpr (fun _ v => ((q _).mp v).1),_,(h.2 _ hα).2,?_⟩
    intro i
    exact ⟨fun v => ((q _).mp v).2,
      fun ⟨a,w,g⟩ => (q _).mpr ⟨(pair_domain m w).2,a,w,g⟩⟩)
  refine ⟨E,H,⟨_,h⟩,u,fun _ a => (k _ a).1,fun _ a => (k _ a).2,?_⟩
  intro α hα
  obtain ⟨_,v,z⟩ := l α hα
  rw [map_at h v]
  exact z

theorem family.member (c : family M d E H) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (w : WF M F d W) (hα : M.mem α M.omegaOne) : M.mem (M.app H α) W :=
  tree_mem m inj (c.test _ hα) (c.digits _ hα) w

theorem cofinal_cell {Q : M.obj → M.obj → Prop} (m : M.Rel I M.omegaOne R Q)
    (k : M.AtMost I M.omega) (tot : ∀ β, M.mem β M.omegaOne → ∃ i, M.mem i I ∧ Q i β) :
    ∃ i, M.mem i I ∧ ∀ β, M.mem β M.omegaOne →
      ∃ γ, M.mem γ M.omegaOne ∧ M.mem β γ ∧ Q i γ := by
  apply Classical.byContradiction
  intro no
  apply uncountable M
  apply cover_bound (r := R) ⟨M.omega_card,.inl rfl⟩ k
  · intro β hβ
    obtain ⟨i,hi,u⟩ := tot β hβ
    exact ⟨i,hi,(m.2 _ _ hi hβ).mpr u⟩
  · intro i hi B s
    obtain ⟨β,hβ,v⟩ : ∃ β, M.mem β M.omegaOne ∧
        ¬∃ γ, M.mem γ M.omegaOne ∧ M.mem β γ ∧ Q i γ := by
      apply Classical.byContradiction
      intro h
      exact no ⟨i,hi,fun β y => Classical.byContradiction fun t => h ⟨β,y,t⟩⟩
    obtain ⟨δ,hδ,l⟩ := larger (first M) hβ
    refine trans (sub_bound ?_) (below_one hδ)
    intro γ g
    obtain ⟨hγ,j⟩ := (s _).mp g
    rcases (first M).1.1.2.2 _ _ hγ hβ with e|e|e
    · exact e.symm ▸ l
    · exact (first M).1.1.2.1 _ hδ _ l _ e
    · exact (v ⟨_,hγ,e,(m.2 _ _ hi hγ).mp j⟩).elim

end IU13B.ModelBT.Wadge.Rank
