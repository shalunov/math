import AntichainChoice16410
/-! Internal boundedness at the second uncountable cardinal.
All subsets and maps used in the size and cofinality arguments are objects of M. -/

set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel.Bank13B2
open IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}


theorem one_inf (M : ZFCModel.{u}) : M.InfiniteCard M.omegaOne :=
  ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩

theorem two_inf (M : ZFCModel.{u}) : M.InfiniteCard M.omegaTwo :=
  ⟨M.laws.omegaTwo_spec.1,.inr (M.laws.omegaTwo_spec.1.1.1 _
    M.laws.omegaTwo_spec.2.1 _ M.laws.omegaOne_spec.2.1)⟩

theorem count_bound (M : ZFCModel.{u}) : M.AtMost M.omega M.omegaOne :=
  sub_bound (M.laws.omegaOne_spec.1.1.1 _ M.laws.omegaOne_spec.2.1)

theorem slot_bound {I : M.obj} (hI : M.Product M.omegaOne M.omega I) :
    M.AtMost I M.omegaOne := by
  obtain ⟨A,hA⟩ := M.cartesian M.omegaOne M.omegaOne
  exact trans (product_bound hI hA (M.refl_bound _) (count_bound M))
    (square (one_inf M) hA)

theorem ordinal_small {a : M.obj} (ha : M.mem a M.omegaTwo) :
    M.AtMost a M.omegaOne := by
  have o := M.laws.omegaTwo_spec
  obtain ⟨d,hd,e,le⟩ := initial (ord_mem o.1.1 ha)
  have h : M.mem d M.omegaTwo :=
    le.elim (fun t => t.symm ▸ ha) fun t => o.1.1.1 _ ha _ t
  rcases o.1.1.2.2 _ _ h o.2.1 with t|t|t
  · exact t ▸ small_of_equinum e
  · exact trans (small_of_equinum e) (sub_bound (M.laws.omegaOne_spec.1.1.1 _ t))
  · rcases o.2.2 _ hd t with p|p
    · exact (not_self M _ (p ▸ h : M.mem d d)).elim
    · exact (not_self M _ (o.1.1.1 _ h _ p)).elim

/-- Regularity, in the strict-bound form needed for supports. -/
theorem strict_bound {S : M.obj} (hs : M.sub S M.omegaTwo)
    (hc : M.AtMost S M.omegaOne) : ∃ a, M.mem a M.omegaTwo ∧ M.sub S a := by
  apply Classical.byContradiction
  intro no
  obtain ⟨R,hR⟩ := M.relate S M.omegaTwo (M.env S)
    (fun s => M.mem (s 1) (s 0)) (by int16410)
  change M.Rel S M.omegaTwo R (fun x y => M.mem y x) at hR
  have ord := M.laws.omegaTwo_spec.1.1
  apply smaller M.laws.omegaTwo_spec.1 M.laws.omegaTwo_spec.2.1
  apply cover_bound (r := R) (one_inf M) hc
  · intro x hx
    obtain ⟨y,hy,xy⟩ := larger (two_inf M) hx
    apply Classical.byContradiction
    intro none
    refine no ⟨y,hy,?_⟩
    intro z hz
    have nx : ¬M.mem x z := fun e => none ⟨z,hz,(hR.2 _ _ hz hx).mpr e⟩
    rcases ord.2.2 _ _ (hs _ hz) hx with e|e|e
    · exact e.symm ▸ xy
    · exact ord.2.1 _ hy _ xy _ e
    · exact (nx e).elim
  · intro i hi B hB
    apply trans _ (ordinal_small (hs _ hi))
    apply sub_bound
    intro x hx
    obtain ⟨u,v⟩ := (hB _).mp hx
    exact (hR.2 _ _ hi u).mp v

theorem bounded_map {I f : M.obj} (hi : M.AtMost I M.omegaOne)
    (hf : M.Map f I M.omegaTwo) :
    ∃ a, M.mem a M.omegaTwo ∧ ∀ i, M.mem i I → M.mem (M.app f i) a := by
  obtain ⟨X,hX⟩ := M.cut M.omegaTwo (M.env f)
    (fun s => ∃ i, M.atPair (s 1) i (s 0)) (by int16410)
  change ∀ x, M.mem x X ↔ M.mem x M.omegaTwo ∧ ∃ i, M.atPair f i x at hX
  obtain ⟨R,hR⟩ := M.relate X I (M.env f)
    (fun s => M.atPair (s 2) (s 1) (s 0)) (by int16410)
  have sm : M.AtMost X I := by
    apply disjoint_codes hR
    · intro x hx
      obtain ⟨i,e⟩ := ((hX _).mp hx).2
      exact ⟨i,(pair_domain hf e).1,e⟩
    · intro x y i _ _ _ e b
      exact (map_at hf e).symm.trans (map_at hf b)
  obtain ⟨a,ha,sub⟩ := strict_bound (S := X) (fun _ h => ((hX _).mp h).1) (trans sm hi)
  exact ⟨a,ha,fun i h => sub _ ((hX _).mpr ⟨(hf.2 _ h).1,i,(hf.2 _ h).2⟩)⟩

end IU16410.ZFCModel.Bank13B2
