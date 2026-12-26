import ActionChain16412

/-! One host of size exactly K simultaneously receives all groups of size
at most the model's first uncountable cardinal. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {G P : GroupCode M} {A B r f l : M.obj}

theorem subgroup_code (h : P.subgroup A) :
    ∃ H : GroupCode M, H.carrier = A ∧ H.id = P.id ∧
      ∀ x y, M.mem x A → M.mem y A → H.prod x y = P.prod x y := by
  obtain ⟨D,hD⟩ := M.cartesian A A
  obtain ⟨t,ht⟩ := M.relate D A (M.env P.mul)
    (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  obtain ⟨m,hm,e⟩ := select ht (by
    intro p hp
    obtain ⟨x,y,hx,hy,rfl⟩ := (hD _).mp hp
    exact ⟨_,h.2.2.2 _ _ hx hy,at_mul (prod_graph P (h.1 _ hx) (h.1 _ hy))⟩)
  have mul (x y) (hx : M.mem x A) (hy : M.mem y A) :
      M.productAt m x y = M.productAt P.mul x y :=
    (prod_unique P (x := x) (y := y) (z := M.productAt m x y)
      ⟨_,rfl,e _ ((hD _).mpr ⟨x,y,hx,hy,rfl⟩)⟩).symm
  obtain ⟨q,hq⟩ := M.relate A A (M.env P.inv)
    (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  obtain ⟨v,hv,b⟩ := select hq (fun _ hx => ⟨_,h.2.2.1 _ hx,(P.unary.2 _ (h.1 _ hx)).2⟩)
  have iv (x) (hx : M.mem x A) : M.app v x = M.app P.inv x := (map_at P.unary (b _ hx)).symm
  refine ⟨⟨A,m,P.id,v,h.2.1,⟨D,hD,hm⟩,hv,?_,?_,?_⟩,rfl,rfl,mul⟩
  · intro x y z hx hy hz
    rw [mul _ _ hx hy,mul _ _ hy hz,mul (M.productAt P.mul x y) z (h.2.2.2 _ _ hx hy) hz,
      mul x (M.productAt P.mul y z) hx (h.2.2.2 _ _ hy hz)]
    exact P.assoc _ _ _ (h.1 _ hx) (h.1 _ hy) (h.1 _ hz)
  · intro x hx
    rw [mul _ _ h.2.1 hx,mul _ _ hx h.2.1]
    exact P.unit_law _ (h.1 _ hx)
  · intro x hx
    rw [iv _ hx,mul (M.app P.inv x) x (h.2.2.1 _ hx) hx,mul x (M.app P.inv x) hx (h.2.2.1 _ hx)]
    exact P.inv_law _ (h.1 _ hx)

theorem embed_twice {H : GroupCode M} (a : Embedding G H r) (b : Embedding H P f) :
    ∃ j, Embedding G P j := by
  obtain ⟨j,hj,e⟩ := pull_graph a.1.1 b.1.1
  refine ⟨j,⟨hj,?_,?_⟩,?_⟩
  · rw [e _ G.unit_mem,a.1.2.1,b.1.2.1]
  · intro x y hx hy
    rw [e _ (prod_mem G hx hy),a.1.2.2 _ _ hx hy,e _ hx,e _ hy,
      b.1.2.2 _ _ (a.1.1.2 _ hx).1 (a.1.1.2 _ hy).1]
  · intro x y hx hy eq
    rw [e _ hx,e _ hy] at eq
    exact a.2 _ _ hx hy (b.2 _ _ (a.1.1.2 _ hx).1 (a.1.1.2 _ hy).1 eq)

theorem one_universal (hc : M.Equinum (M.power M.omega) M.K) :
    ∃ H : GroupCode M, H.carrier = M.K ∧
      ∀ G : GroupCode M, M.AtMost G.carrier M.omegaOne → ∃ f, Embedding G H f := by
  obtain ⟨P,s⟩ := permutations M
  obtain ⟨X,Y,U,h⟩ := closed_actions P hc
  obtain ⟨A,ha,le,la⟩ := generated_bound P M.laws.K_spec.1 h.inside h.small
  obtain ⟨B,eq,id,mul⟩ := subgroup_code ha
  obtain ⟨H,he,j,hj⟩ := pad_K (G := B) hc (by rw [eq]; exact la)
  refine ⟨H,he,?_⟩
  intro G size
  obtain ⟨r,a,v⟩ := h.embed s G size
  have m (x) (hx : M.mem x G.carrier) : M.mem (M.app r x) A := le _ (v _ _ (a.graph.2 _ hx).2)
  apply embed_twice (H := B) (r := r) _ hj
  refine ⟨⟨?_,a.unit.trans id.symm,?_⟩,a.inj⟩
  · rw [eq]
    exact ⟨a.graph.1,fun _ hx => ⟨m _ hx,(a.graph.2 _ hx).2⟩⟩
  · intro x y hx hy
    rw [a.mul _ _ hx hy,mul _ _ (m _ hx) (m _ hy)]

theorem small_spectrum (hc : M.Equinum (M.power M.omega) M.K)
    (hl : M.InfiniteCard l) (le : M.sub l M.omegaOne) : SpectrumAt M l M.one := by
  obtain ⟨H,he,u⟩ := one_universal (M := M) hc
  have hs : M.Equinum H.carrier M.K := by
    rw [he]
    exact antisymm (M := M) (M.refl_bound _) (M.refl_bound _)
  have univ (G : GroupCode M) (hg : M.AtMost G.carrier l) :=
    u G (trans (M := M) hg (sub_bound (M := M) le))
  exact ⟨small_minimum hl (p := M.two) (.inl rfl) (fun _ _ => trivial) H hs univ,
    fun _ hp => small_minimum hl hp (fun _ a => a) H hs univ⟩

end IU16410.Spectrum
