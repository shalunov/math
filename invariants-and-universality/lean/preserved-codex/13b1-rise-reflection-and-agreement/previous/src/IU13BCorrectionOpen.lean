import IU13BCorrectionMatrix

namespace IU13B.ModelBT.Wadge.Projective.Columns
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
variable {M : ZFCModel.{0}}
  {A D H K T B P R S W U V X Y F t c f e a b x y i j k m n p q u v z : M.obj}
set_option maxHeartbeats 900000

theorem room (hn : M.mem n M.omega) :
    ∃ k, M.mem k M.omega ∧ M.mem M.empty k ∧ M.sub n k ∧ ∀ i, M.mem i n → M.mem (M.succ i) k := by
  have z := M.laws.infinity.1.1
  obtain ⟨k,hk,u,v⟩ := two_lengths (M.laws.infinity.1.2 _ hn) (M.laws.infinity.1.2 _ z)
  have nk := u _ ((M.mem_succ n n).mpr (.inr rfl))
  refine ⟨k,hk,v _ ((M.mem_succ _ _).mpr (.inr rfl)),M.omega_ord.2.1 _ hk _ nk,?_⟩
  intro i hi
  have a := sub_succ (ord_mem M.omega_ord hn) hi
  rcases M.omega_ord.2.2 _ _ (M.laws.infinity.1.2 _ (M.omega_ord.1 _ hn _ hi)) hn with h|h|h
  · exact h.symm ▸ nk
  · exact M.omega_ord.2.1 _ hk _ nk _ h
  exact (not_self M n (a n h)).elim

theorem Choice.locality (r : Index M A D T K e c f) (o : OpenMatrix M R)
    (hx : real M x) (hy : real M y) (ma : M.Map a M.omega M.omega)
    (mb : M.Map b M.omega M.omega) (hn : M.mem n M.omega)
    (ch : Choice M M.omega M.empty A R c f e x y a b v n) :
    ∃ k, M.mem k M.omega ∧ ∀ x' y' a' b', real M x' → real M y' →
      M.Map a' M.omega M.omega → M.Map b' M.omega M.omega →
      same M k x x' → same M k y y' → extendsAt M k a a' → extendsAt M k b b' →
      Choice M M.omega M.empty A R c f e x' y' a' b' v n := by
  rcases ch with ⟨hz,⟨w,l,u⟩,m⟩|⟨j,w,hj,g,b',s,t⟩
  · have hw := r.reals _ (pair_domain r.rows l).2
    have diff : ∃ i, M.mem i M.omega ∧ ¬same M i x w := by
      apply Classical.byContradiction
      intro bad
      exact u (same_all hx hw (fun i hi => Classical.byContradiction (fun h => bad ⟨i,hi,h⟩)))
    obtain ⟨i,hi,g⟩ := diff
    obtain ⟨j,hj,k⟩ := o _ _ _ _ hx hy ma mb m
    obtain ⟨n',hn',p,q⟩ := two_lengths hi hj
    refine ⟨n',hn',?_⟩
    intro x' y' a' b' w' z' d h sx sy ea eb
    refine .inl ⟨hz,⟨w,l,fun eq => g ?_⟩,k _ _ _ _ w' z' d h (sx.restrict q)
      (sy.restrict q) (fun _ v => ea _ (q _ v)) (fun _ v => eb _ (q _ v))⟩
    exact eq ▸ sx.restrict p
  refine ⟨n,hn,?_⟩
  intro x' y' a' b'' _ _ ma' _ sx sy ea _
  exact .inr ⟨j,w,hj,g,b',fun _ h => (s _ h).trans (sx _ h),finite_test t ma ma' sy ea⟩

theorem switch_open (r : Index M A D T K e c f) (o : OpenMatrix M R)
    (s : Realizes M A R c f e S) : OpenMatrix M S := by
  intro x y p b hx hy mp mb v
  obtain ⟨a,t⟩ := tail mp
  have w := (switch_iff mp mb t).mp ((s _ _ _ _ hx hy mp mb).mp v)
  obtain ⟨n,hn,g⟩ := Choice.locality r o hx hy t.1 mb (mb.2 _ M.laws.infinity.1.1).1 w
  obtain ⟨k,hk,z,sub,u⟩ := room hn
  refine ⟨k,hk,?_⟩
  intro x' y' p' b' hx' hy' mp' mb' sx sy ep eb
  obtain ⟨a',t'⟩ := tail mp'
  apply (s _ _ _ _ hx' hy' mp' mb').mpr
  apply (switch_iff mp' mb' t').mpr
  rw [←ep _ z,←eb _ z]
  refine g _ _ _ _ hx' hy' t'.1 mb' (sx.restrict sub) (sy.restrict sub) ?_
    (fun _ v => eb _ (sub _ v))
  intro i hi
  have l := M.omega_ord.1 _ hn _ hi
  rw [t.eq mp l,t'.eq mp' l,ep _ (u _ hi)]

theorem correct (top : ∀ U, M.mem U T ↔ CantorOpen M U)
    (sigma : Generated M (M.power M.omega) T B)
    (sec : Sections M (M.power M.omega) B A)
    (count : M.AtMost D M.omega) (sub : M.sub D (M.power M.omega))
    (o : OpenMatrix M R) (out : Outside M D A R) : SigmaTwo M A := by
  by_cases ne : ∃ x, M.mem x D
  · obtain ⟨K,e,c,f,r⟩ := make_index top sigma sec count sub ne
    obtain ⟨S,s⟩ := switch_set (M := M) A R c f e
    refine ⟨S,switch_open r o s,fun x y hx hy => (switch_spec r top out hx hy).trans ?_⟩
    exact exists_congr fun p => and_congr_right fun mp =>
      forall_congr' fun b => imp_congr_right fun mb => (s _ _ _ _ hx hy mp mb).symm
  exact ⟨R,o,fun x y hx hy => out x y hx hy (fun h => ne ⟨x,h⟩)⟩

end IU13B.ModelBT.Wadge.Projective.Columns
