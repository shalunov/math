import IU13BNativeMSPackedRankBranches

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem internal_two_natural_strict_bound {i j : M.obj}
    (iw : M.mem i M.omega) (jw : M.mem j M.omega) :
    ∃ n, M.mem n M.omega ∧ M.mem i n ∧ M.mem j n := by
  rcases M.omega_ord.2.2 _ _ iw jw with rfl | lt | gt
  · exact ⟨_,M.laws.infinity.1.2 _ iw,(M.mem_succ _ _).mpr (.inr rfl),(M.mem_succ _ _).mpr (.inr rfl)⟩
  · exact ⟨_,M.laws.infinity.1.2 _ jw,(M.mem_succ _ _).mpr (.inl lt),(M.mem_succ _ _).mpr (.inr rfl)⟩
  · exact ⟨_,M.laws.infinity.1.2 _ iw,(M.mem_succ _ _).mpr (.inr rfl),(M.mem_succ _ _).mpr (.inl gt)⟩

private theorem event_active_on_longer_bits {π l r n m l₀ r₀ s : M.obj}
    (lb : BitsAt M l n l₀) (rb : BitsAt M r n r₀) (mn : M.sub m n)
    (act : WeakKeyActive M π l r m s M.empty M.one M.two) :
    WeakKeyActive M π l₀ r₀ n s M.empty M.one M.two := by
  obtain ⟨j,m',z,a,k,mm,h⟩ := act
  have inc : M.sub m' n := fun i ii => mn _ (mm _ ii)
  have hp := (observed_game_inputs_is_prefix_local
    (fun i iw => (lb.2 _ (inc _ iw)).symm)
    (fun i iw => (rb.2 _ (inc _ iw)).symm) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).mp h
  exact ⟨j,m',z,a,k,inc,hp⟩

private theorem exact_bits (M : ZFCModel.{0}) (a n : M.obj) : ∃ b, BitsAt M a n b := by
  obtain ⟨b,h⟩ := M.cut n (M.env a) (fun q => M.mem (q 0) (q 1)) (by sets16410)
  change ∀ j, M.mem j b ↔ M.mem j n ∧ M.mem j a at h
  exact ⟨b,fun j h' => ((h j).mp h').1,fun k kn => (h k).trans (and_iff_right kn)⟩

theorem packed_rank_branch_reads_active_comparisons
    {π F O J θ l r f : M.obj}
    (fm : M.Map f M.omega θ)
    (h : ∀ n l₀ r₀ g, M.mem n M.omega →
      BitsAt M l n l₀ → BitsAt M r n r₀ → M.Map g n θ → M.sub g f →
      WeakPackedRanks M π F O J n l₀ r₀ g M.empty M.one M.two) :
    (∀ i s w A, M.mem i M.omega → M.mem w M.omega → M.atPair F i s →
      WeakKeyActive M π l r w s M.empty M.one M.two → M.atPair O i A →
      M.mem (M.app f i) A) ∧
    ∀ i j s t u v e p, M.mem i M.omega → M.mem j M.omega →
      M.mem u M.omega → M.mem v M.omega →
      M.atPair F i s → M.atPair F j t →
      WeakKeyActive M π l r u s M.empty M.one M.two →
      WeakKeyActive M π l r v t M.empty M.one M.two →
      e = M.ordered i j → M.atPair J e p →
      ∃ d, M.atPair p (M.app f i) d ∧ M.mem (M.app f j) d := by
  constructor
  · intro i s w A iw ww fs act ra
    obtain ⟨n,nw,inn,wn⟩ := internal_two_natural_strict_bound iw ww
    obtain ⟨l₀,lb⟩ := exact_bits M l n
    obtain ⟨r₀,rb⟩ := exact_bits M r n
    obtain ⟨g,gMap,gsub⟩ := restrict_map fm (M.omega_ord.1 _ nw)
    have eq := map_at fm (gsub _ (gMap.2 _ inn).2)
    exact eq ▸ (h _ _ _ _ nw lb rb gMap gsub).1 _ _ _ inn
      ⟨_,fs,event_active_on_longer_bits lb rb (M.omega_ord.2.1 _ nw _ wn) act⟩ ra (gMap.2 _ inn).2
  · intro i j s t u v e p iw jw uw vw fs ft ac bc ep ep'
    obtain ⟨a,aw,ia,ja⟩ := internal_two_natural_strict_bound iw jw
    obtain ⟨b,bw,ub,vb⟩ := internal_two_natural_strict_bound uw vw
    obtain ⟨n,nw,an,bn⟩ := internal_two_natural_strict_bound aw bw
    have ni := M.omega_ord.2.1 _ nw _ an _ ia
    have nj := M.omega_ord.2.1 _ nw _ an _ ja
    have nu := M.omega_ord.2.1 _ nw _ bn _ ub
    have nv := M.omega_ord.2.1 _ nw _ bn _ vb
    obtain ⟨l₀,lb⟩ := exact_bits M l n
    obtain ⟨r₀,rb⟩ := exact_bits M r n
    obtain ⟨g,gMap,gsub⟩ := restrict_map fm (M.omega_ord.1 _ nw)
    obtain ⟨d,pd,jd⟩ := (h _ _ _ _ nw lb rb gMap gsub).2 _ _ _ _ _ _ ni nj
      ⟨_,fs,event_active_on_longer_bits lb rb (M.omega_ord.2.1 _ nw _ nu) ac⟩
      ⟨_,ft,event_active_on_longer_bits lb rb (M.omega_ord.2.1 _ nw _ nv) bc⟩ ep ep'
      (gMap.2 _ ni).2 (gMap.2 _ nj).2
    exact ⟨_,(map_at fm (gsub _ (gMap.2 _ ni).2)) ▸ pd,
      (map_at fm (gsub _ (gMap.2 _ nj).2)) ▸ jd⟩

end IU13B1.NativeProjection
