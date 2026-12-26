import BoundedHull16412

/-! Closure of a countable set inside a coded group. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {A B D k f Y : M.obj}

theorem omega_inf (N : ZFCModel.{u}) : N.InfiniteCard N.omega := ⟨N.omega_card,.inl rfl⟩
theorem one_inf (N : ZFCModel.{u}) : N.InfiniteCard N.omegaOne :=
  ⟨N.laws.omegaOne_spec.1,.inr N.laws.omegaOne_spec.2.1⟩

theorem omega_sub (h : M.InfiniteCard k) : M.sub M.omega k := by
  rcases h.2 with rfl|e
  · exact fun _ hx => hx
  · exact h.1.1.1 _ e

theorem union_size (hk : M.InfiniteCard k) (ha : M.AtMost A k) (hb : M.AtMost B k)
    (h : ∀ z, M.mem z D → M.mem z A ∨ M.mem z B) : M.AtMost D k := by
  obtain ⟨r,hr⟩ := M.relate M.omega D (push M.empty (push A (M.env B)))
    (fun s => (s 0 = s 2 ∧ M.mem (s 1) (s 3)) ∨ (¬ s 0 = s 2) ∧ M.mem (s 1) (s 4))
    (by sets16410)
  apply cover_bound (M := M) (r := r) hk (sub_bound (M := M) (omega_sub hk))
  · intro z hz
    rcases h _ hz with hx|hx
    · exact ⟨_,M.laws.infinity.1.1,(hr.2 _ _ M.laws.infinity.1.1 hz).mpr (.inl ⟨rfl,hx⟩)⟩
    · have ho : M.mem M.one M.omega := M.laws.infinity.1.2 _ M.laws.infinity.1.1
      exact ⟨_,ho,(hr.2 _ _ ho hz).mpr (.inr ⟨M.succ_ne _,hx⟩)⟩
  · intro i hi X hX
    have e (x) (hx : M.mem x X) : (i = M.empty ∧ M.mem x A) ∨ (¬i = M.empty) ∧ M.mem x B :=
      (hr.2 i x hi ((hX _).mp hx).1).mp ((hX _).mp hx).2
    by_cases hit : i = M.empty
    · exact trans (M := M) (sub_bound (M := M)
        (fun x hx => ((e x hx).resolve_right (fun g => g.1 hit)).2)) ha
    · exact trans (M := M) (sub_bound (M := M)
        (fun x hx => ((e x hx).resolve_left (fun g => hit g.1)).2)) hb

theorem union_bound (hk : M.InfiniteCard k) (ha : M.AtMost A k) (hb : M.AtMost B k) :
    M.AtMost (M.sUnion (M.pair A B)) k := by
  apply union_size (M := M) hk ha hb
  intro z hz
  obtain ⟨a,ha,h⟩ := (M.laws.union_spec _ _).mp hz
  rcases (M.laws.pair_spec _ _ _).mp ha with rfl|rfl
  · exact .inl h
  · exact .inr h

theorem singleton_bound (hk : M.InfiniteCard k) (x : M.obj) :
    M.AtMost (M.singleton x) k :=
  single_bound (M := M) (x := x) (fun _ h => ((M.laws.pair_spec _ _ _).mp h).elim id id)
    (omega_sub hk _ M.laws.infinity.1.1)

theorem image_size (hf : M.Map f A B) (hl : M.AtMost D k)
    (hs : ∀ z, M.mem z Y → ∃ i, M.mem i D ∧ M.atPair f i z) : M.AtMost Y k := by
  obtain ⟨r,hr⟩ := M.relate Y D (M.env f)
    (fun s => M.atPair (s 2) (s 1) (s 0)) (by sets16410)
  exact trans (M := M) (disjoint_codes hr hs
    (fun _ _ _ _ _ _ h h' => (map_at hf h).symm.trans (map_at hf h'))) hl

theorem subsmall {S} (h : M.sub S A) (hs : M.AtMost A k) : M.AtMost S k :=
  trans (M := M) (sub_bound (M := M) h) hs

variable (G : GroupCode M)

theorem generated_bound (hk : M.InfiniteCard k) {S} (hs : M.sub S G.carrier) (hc : M.AtMost S k) :
    ∃ A, G.subgroup A ∧ M.sub S A ∧ M.AtMost A k := by
  let Q := M.sUnion (M.pair S (M.singleton G.id))
  have hQ := union_bound (M := M) hk hc (singleton_bound (M := M) hk G.id)
  obtain ⟨t,ht⟩ := M.relate (M.power G.carrier) G.carrier
    (push Q (push G.inv (M.env G.mul)))
    (fun s => M.mem (s 1) (s 2) ∨ (∃ x, M.mem x (s 0) ∧ M.atPair (s 3) x (s 1)) ∨
      ∃ x y, M.mem x (s 0) ∧ M.mem y (s 0) ∧ MulAt M (s 4) x y (s 1))
    (by unfold MulAt; sets16410)
  change M.Rel (M.power G.carrier) G.carrier t (fun A z =>
    M.mem z Q ∨ (∃ x, M.mem x A ∧ M.atPair G.inv x z) ∨
      ∃ x y, M.mem x A ∧ M.mem y A ∧ MulAt M G.mul x y z) at ht
  have small (A) (ha : M.sub A G.carrier) (count : M.AtMost A k)
      (B) (hb : Slice M G.carrier t A B) : M.AtMost B k := by
    obtain ⟨V,hV⟩ := M.cut B (push A (M.env G.inv))
      (fun s => ∃ x, M.mem x (s 1) ∧ M.atPair (s 2) x (s 0)) (by sets16410)
    obtain ⟨P,hP⟩ := M.cut B (push A (M.env G.mul))
      (fun s => ∃ x y, M.mem x (s 1) ∧ M.mem y (s 1) ∧ MulAt M (s 2) x y (s 0))
      (by unfold MulAt; sets16410)
    have iv := image_size (M := M) G.unary count (Y := V) (fun _ h => ((hV _).mp h).2)
    obtain ⟨D,hD⟩ := M.cartesian A A
    obtain ⟨_,_,hm⟩ := G.binary
    have ip := image_size (M := M) hm (prod_le (M := M) hk hD count count) (Y := P)
      (by
        intro z hz
        obtain ⟨x,y,hx,hy,e⟩ := ((hP _).mp hz).2
        exact ⟨_,(hD _).mpr ⟨x,y,hx,hy,rfl⟩,at_mul e⟩)
    apply union_size (M := M) hk hQ (union_bound (M := M) hk iv ip)
    intro z hz
    obtain ⟨h,m⟩ := (hb _).mp hz
    rcases (ht.2 _ _ ((M.laws.power_spec _ _).mpr ha) h).mp m with a|a|a
    · exact .inl a
    · exact .inr ((M.laws.union_spec _ _).mpr
        ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),(hV _).mpr ⟨hz,a⟩⟩)
    · exact .inr ((M.laws.union_spec _ _).mpr
        ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),(hP _).mpr ⟨hz,a⟩⟩)
  obtain ⟨r,U,hr,hu⟩ := build_hull (M := M) M.omega_ord hk (sub_bound (M := M) (omega_sub hk)) small
  obtain ⟨A,hA,step⟩ := hr.stage M.laws.infinity.1.1
  have start (x) (hx : M.mem x G.carrier) (q : M.mem x Q) : M.mem x U :=
    step _ hx ((ht.2 _ _ ((M.laws.power_spec _ _).mpr hA.sub) hx).mpr (.inl q))
  refine ⟨U,⟨hr.prefixAll.sub,start _ G.unit_mem
    ((NameProof.insert_spec (M := M) _ _ _).mpr (.inr rfl)),?_,?_⟩,
    fun x h => start _ (hs _ h) ((NameProof.insert_spec (M := M) _ _ _).mpr (.inl h)),hu⟩
  · intro x hx
    obtain ⟨B,hB,h,_,s⟩ := hr.two (omega_inf M) hx hx
    have hm := G.unary.2 _ (hr.prefixAll.sub _ hx)
    exact s _ hm.1 ((ht.2 _ _ ((M.laws.power_spec _ _).mpr hB) hm.1).mpr (.inr (.inl ⟨x,h,hm.2⟩)))
  · intro x y hx hy
    obtain ⟨B,hB,p,q,s⟩ := hr.two (omega_inf M) hx hy
    have hm := prod_mem G (hB _ p) (hB _ q)
    exact s _ hm ((ht.2 _ _ ((M.laws.power_spec _ _).mpr hB) hm).mpr
      (.inr (.inr ⟨_,_,p,q,prod_graph G (hB _ p) (hB _ q)⟩)))

theorem generated_small {S} (hs : M.sub S G.carrier) (hc : M.AtMost S M.omega) :
    ∃ A, G.subgroup A ∧ M.sub S A ∧ M.AtMost A M.omega :=
  generated_bound G (omega_inf M) hs hc

end IU16410.Spectrum
