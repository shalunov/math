import RelayLevyForcingNative
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {δ p n m a : V.obj}

theorem levy_extend_domain (h : V.Map p n δ) (s : V.sub n m) (a₀ : V.mem a δ) :
    ∃ q, V.Map q m δ ∧ V.sub p q ∧
      ∀ i, V.mem i m → ¬V.mem i n → V.atPair q i a := by
  obtain ⟨q,r⟩ := V.relate m δ (push p (push n (V.env a)))
    (fun t => V.atPair (t 2) (t 0) (t 1) ∨ (¬V.mem (t 0) (t 3) ∧ t 1 = t 4))
    (by sets16410)
  change V.Rel m δ q (fun i j => V.atPair p i j ∨ (¬V.mem i n ∧ j = a)) at r
  have hm := (r.map (fun i _ => by
    by_cases ni : V.mem i n
    · exact ⟨_,(h.2 _ ni).1,.inl (h.2 _ ni).2, fun j _ jr =>
        jr.elim (fun z => (map_at h z).symm) (fun z => (z.1 ni).elim)⟩
    · exact ⟨_,a₀,.inr ⟨ni,rfl⟩,fun j _ jr =>
        jr.elim (fun z => (ni (pair_domain h z).1).elim) And.right⟩)).1
  refine ⟨q,hm,?_,fun i j q => (r.2 _ _ j a₀).mpr (.inr ⟨q,rfl⟩)⟩
  intro t ht
  obtain ⟨i,hi,rfl⟩ := h.1 _ ht
  exact (r.2 _ _ (s _ hi) (h.2 _ hi).1).mpr (.inl (h.2 _ hi).2)

theorem levy_range_dense (V : ZFCModel.{0}) (δ a : V.obj) (ha : V.mem a δ) :
    ∃ D, (∀ p, V.mem p D ↔ LevyCondition V δ p ∧ ∃ i, V.mem i V.omega ∧ V.atPair p i a) ∧
      ∀ p, (levyOrder V δ).valid p → ∃ q, V.mem q D ∧ IU11121.Forcing.Refines (levyOrder V δ) q p := by
  let M := levyPresentation V δ
  obtain ⟨D,d⟩ := V.cut M.carrier (push V.omega (V.env a))
    (fun s => ∃ i, V.mem i (s 1) ∧ V.atPair (s 0) i (s 2)) (by sets16410)
  have ds (p) : V.mem p D ↔ LevyCondition V δ p ∧ ∃ i, V.mem i V.omega ∧ V.atPair p i a :=
    (d _).trans (and_congr (M.valid _) Iff.rfl)
  refine ⟨D,ds,?_⟩
  intro p hp
  obtain ⟨n,hn,hp'⟩ := hp
  have sub : V.sub n (V.succ n) := fun _ u => (V.mem_succ _ _).mpr (.inl u)
  have nn : V.mem n (V.succ n) := (V.mem_succ _ _).mpr (.inr rfl)
  obtain ⟨q,k,w,u⟩ := levy_extend_domain hp'.map sub ha
  have k₀ : LevyCondition V δ q := ⟨_,V.laws.infinity.1.2 _ hn,LevyGraph.of_map k⟩
  exact ⟨q,(ds _).mpr ⟨k₀,n,hn,u _ nn (not_self V n)⟩,k₀,⟨n,hn,hp'⟩,w⟩

theorem levy_domain_dense (V : ZFCModel.{0}) (δ i a : V.obj)
    (hi : V.mem i V.omega) (ha : V.mem a δ) :
    ∃ D, (∀ p, V.mem p D ↔ LevyCondition V δ p ∧ ∃ j, V.mem j δ ∧ V.atPair p i j) ∧
      ∀ p, (levyOrder V δ).valid p → ∃ q, V.mem q D ∧ IU11121.Forcing.Refines (levyOrder V δ) q p := by
  let M := levyPresentation V δ
  obtain ⟨D,d⟩ := V.cut M.carrier (push δ (V.env i))
    (fun s => ∃ j, V.mem j (s 1) ∧ V.atPair (s 0) (s 2) j) (by sets16410)
  have ds (p) : V.mem p D ↔ LevyCondition V δ p ∧ ∃ j, V.mem j δ ∧ V.atPair p i j :=
    (d _).trans (and_congr (M.valid _) Iff.rfl)
  refine ⟨D,ds,?_⟩
  intro p hp
  obtain ⟨n,hn,hp'⟩ := hp
  have hv : LevyCondition V δ p := ⟨n,hn,hp'⟩
  rcases V.omega_ord.2.2 i n hi hn with h|small|large
  · have sub : V.sub n (V.succ i) := fun j w => (V.mem_succ _ _).mpr (.inl (h.symm ▸ w))
    obtain ⟨q,k,w,_⟩ := levy_extend_domain hp'.map sub ha
    have k₀ : LevyCondition V δ q := ⟨_,V.laws.infinity.1.2 _ hi,LevyGraph.of_map k⟩
    obtain ⟨j,hj,hp,_⟩ := (LevyGraph.of_map k).2 _ ((V.mem_succ _ _).mpr (.inr rfl))
    exact ⟨q,(ds _).mpr ⟨k₀,j,hj,hp⟩,k₀,hv,w⟩
  · obtain ⟨j,hj,hp,_⟩ := hp'.2 _ small
    exact ⟨p,(ds _).mpr ⟨hv,j,hj,hp⟩,hv,hv,fun _ h => h⟩
  · have sub : V.sub n (V.succ i) :=
      fun j w => (V.mem_succ _ _).mpr (.inl (V.omega_ord.2.1 _ hi _ large _ w))
    obtain ⟨q,k,w,_⟩ := levy_extend_domain hp'.map sub ha
    have k₀ : LevyCondition V δ q := ⟨_,V.laws.infinity.1.2 _ hi,LevyGraph.of_map k⟩
    obtain ⟨j,hj,hp,_⟩ := (LevyGraph.of_map k).2 _ ((V.mem_succ _ _).mpr (.inr rfl))
    exact ⟨q,(ds _).mpr ⟨k₀,j,hj,hp⟩,k₀,hv,w⟩

end IU13B2.Dyadic.InternalTree.Loom
