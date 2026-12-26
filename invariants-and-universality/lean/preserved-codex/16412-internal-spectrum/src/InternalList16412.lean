import EnlargeGuest16412

/-! One internal catalogue of groups on K. The index is separated by a
membership formula. Its family graph is the internal identity on that
set of codes. Decoding valid entries never requires an external subset. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {k a b c d f : M.obj}

theorem graph_subset (hp : M.Product a b c) (hf : M.Map f a b) :
    M.mem f (M.power c) := by
  apply (M.laws.power_spec _ _).mpr
  intro z hz
  obtain ⟨x,hx,e⟩ := hf.1 _ hz
  exact (hp _).mpr ⟨_,_,hx,(hf.2 _ hx).1,e⟩

theorem prod_unique_set (h : M.Product a b c) (h' : M.Product a b d) : c = d :=
  M.laws.ext _ _ fun z => (h z).trans (h' z).symm

theorem codes_bound (hk : M.InfiniteCard k) (hb : M.InfiniteCard b)
    (hk' : M.AtMost k b) (hp : M.AtMost (M.power k) b) :
    ∃ T, M.AtMost T b ∧ ∀ G : GroupCode M, G.carrier = k → M.mem G.code T := by
  obtain ⟨D,hD⟩ := M.cartesian k k
  obtain ⟨C,hC⟩ := M.cartesian D k
  obtain ⟨U,hU⟩ := M.cartesian k (M.power D)
  obtain ⟨V,hV⟩ := M.cartesian (M.power C) U
  obtain ⟨T,hT⟩ := M.cartesian (M.singleton k) V
  have h₂ := square (M := M) hk hD
  have h₃ := prod_le (M := M) hk hC h₂ (M.refl_bound _)
  have bU := prod_le (M := M) hb hU hk' (trans (M := M) (power_mono (M := M) h₂) hp)
  have bV := prod_le (M := M) hb hV (trans (M := M) (power_mono (M := M) h₃) hp) bU
  have bz : M.mem M.empty b := by
    rcases hb.2 with e|e
    · rw [e]; exact M.laws.infinity.1.1
    · exact hb.1.1.1 _ e _ M.laws.infinity.1.1
  have bOne : M.AtMost (M.singleton k) b := single_bound (M := M) (x := k)
    (fun _ h => ((M.laws.pair_spec _ _ _).mp h).elim id id) bz
  refine ⟨_,prod_le (M := M) hb hT bOne bV,?_⟩
  intro G he
  subst k
  obtain ⟨D',hD',hm⟩ := G.binary
  obtain rfl := prod_unique_set (M := M) hD hD'
  have hu := (hU _).mpr ⟨_,_,G.unit_mem,graph_subset (M := M) hD G.unary,rfl⟩
  have hv := (hV _).mpr ⟨_,_,graph_subset (M := M) hC hm,hu,rfl⟩
  exact (hT _).mpr ⟨_,_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),hv,rfl⟩

theorem valid_index (hk : M.InfiniteCard k) (hb : M.InfiniteCard b)
    (hk' : M.AtMost k b) (hp : M.AtMost (M.power k) b) :
    ∃ I, M.AtMost I b ∧ ∀ z, M.mem z I ↔ ∃ G : GroupCode M, G.carrier = k ∧ G.code = z := by
  obtain ⟨T,hT,all⟩ := codes_bound (M := M) hk hb hk' hp
  obtain ⟨I,hI⟩ := M.cut T (M.env k) (fun s => Valid M (s 1) (s 0)) (by apply dValid)
  have inc : M.sub I T := fun _ h => ((hI _).mp h).1
  refine ⟨I,trans (M := M) (sub_bound (M := M) inc) hT,fun z => ?_⟩
  exact ⟨fun h => (valid_iff (M := M)).mp ((hI _).mp h).2,by
    rintro ⟨G,he,rfl⟩
    exact (hI _).mpr ⟨all G he,(valid_iff (M := M)).mpr ⟨G,he,rfl⟩⟩⟩

theorem all_tables (hk : M.InfiniteCard k) (hb : M.InfiniteCard b)
    (hk' : M.AtMost k b) (hp : M.AtMost (M.power k) b) :
    ∃ L : HostList M, M.AtMost L.index b ∧
      (∀ i, M.mem i L.index → (L.entry i).carrier = k) ∧
      ∀ G : GroupCode M, G.carrier = k → ∃ i, M.mem i L.index ∧ L.entry i = G := by
  classical
  obtain ⟨I,hI,spec⟩ := valid_index (M := M) hk hb hk' hp
  obtain ⟨A,_⟩ := power_group M M.empty
  have decode (i) : ∃ G : GroupCode M, M.mem i I → G.carrier = k ∧ G.code = i := by
    by_cases hi : M.mem i I
    · obtain ⟨G,h⟩ := (spec i).mp hi
      exact ⟨G,fun _ => h⟩
    · exact ⟨A,fun h => (hi h).elim⟩
  choose entry he using decode
  obtain ⟨f,hf,hi⟩ := identity_graph M I
  let L : HostList M := ⟨I,entry,f,I,hf,fun i h => (hi i h).symm.trans (he _ h).2.symm⟩
  refine ⟨L,hI,fun i h => (he _ h).1,?_⟩
  intro G hG
  have hc := (spec G.code).mpr ⟨G,hG,rfl⟩
  exact ⟨G.code,hc,group_injective (he _ hc).2⟩

/-- Exact-size hosts with an internal index of size at most K⁺. -/
theorem catalogue (E : CohenExtension.{u}) {b : E.extension.obj}
    (hb : E.extension.Next E.extension.K b) :
    ∃ L : HostList E.extension, E.extension.AtMost L.index b ∧
      (∀ i, E.extension.mem i L.index → E.extension.Equinum (L.entry i).carrier E.extension.K) ∧
      ∀ G : GroupCode E.extension, E.extension.AtMost G.carrier E.extension.K →
        ∃ i, E.extension.mem i L.index ∧ ∃ j, Embedding G (L.entry i) j := by
  let N := E.extension
  obtain ⟨k,hk,hp⟩ := successor_bound E
  obtain rfl := next_unique (M := N) hb hk
  have inf : N.InfiniteCard b :=
    ⟨hb.1,.inr (hb.1.1.1 _ hb.2.1 _ (omega_lt_K N))⟩
  obtain ⟨L,hi,size,all⟩ := all_tables (M := N) N.laws.K_spec.1 inf
    (sub_bound (M := N) (hb.1.1.1 _ hb.2.1)) hp
  refine ⟨L,hi,?_,?_⟩
  · intro i h
    rw [size _ h]
    exact antisymm (M := N) (N.refl_bound _) (N.refl_bound _)
  · intro G hG
    obtain ⟨B,he,h⟩ := pad_K (G := G) (extension_continuum E) hG
    obtain ⟨i,hi',e⟩ := all B he
    exact ⟨i,hi',e.symm ▸ h⟩

end IU16410.Spectrum
