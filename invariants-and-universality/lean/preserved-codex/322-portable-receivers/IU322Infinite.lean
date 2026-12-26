import IU322Bindings

/-! Finite simultaneous witnesses on the infinite-set domain, without
a choice of parametrization. Each row contains the same internal set
of singleton naturals with finitely many extra non-singleton labels. -/
open IU823FO IU16410 Set Function
open scoped Classical
noncomputable section
namespace IU322.Internal
universe u
variable (M : Model.{u})

theorem large_of {A : M.obj} {f : M.obj → M.obj} (hA : M.sub A (M.power M.omega))
    (v : V (base M) f) (rng : ∀ x, M.mem x A → M.mem (f x) M.omega)
    (inj : ∀ x y, M.mem x A → M.mem y A → f x = f y → x = y)
    (onto : ∀ n, M.mem n M.omega → ∃ x, M.mem x A ∧ f x = n) : Large M A := by
  obtain ⟨g,h⟩ := graph_exists M A v
  have k (x) (hx : M.mem x A) : read M g x = f x := graph_read M h hx
  refine ⟨hA,g,fun t => (h t).trans (exists_congr fun x => and_congr_right
    fun hx => by rw [k x hx]),fun x hx => by rw [k x hx]; exact rng _ hx,
    fun x y hx hy eq => inj _ _ hx hy ((k _ hx).symm.trans (eq.trans (k _ hy))),?_⟩
  intro n hn
  obtain ⟨x,hx,e⟩ := onto n hn
  exact ⟨x,hx,(k _ hx).trans e⟩

theorem base_set : ∃ a, Large M a ∧ ∀ w, M.mem w a ↔
    ∃ n, M.mem n M.omega ∧ w = M.singleton n := by
  obtain ⟨a,h⟩ := IU823FO.replace M.omega ((rootV M).pair (rootV M))
  have e (n) : M.sUnion (M.singleton n) = n :=
    M.ext _ _ fun w => by rw [Sets.singleton,join_pair,or_self]
  refine ⟨a,large_of M (f:=M.sUnion) ?_ (rootV M).su ?_ ?_ ?_,h⟩
  · intro w hw
    obtain ⟨n,hn,rfl⟩ := (h _).mp hw
    apply (M.power_spec _ _).mpr
    intro x hx
    rw [M.pair_spec,or_self] at hx
    rwa [hx]
  · intro w hw
    obtain ⟨n,hn,rfl⟩ := (h _).mp hw
    exact (e n).symm ▸ hn
  · intro x y hx hy eq
    obtain ⟨n,_,rfl⟩ := (h _).mp hx
    obtain ⟨m,_,rfl⟩ := (h _).mp hy
    change M.sUnion (M.singleton n) = M.sUnion (M.singleton m) at eq
    rw [e,e] at eq
    rw [eq]
  · exact fun n hn => ⟨_,(h _).mpr ⟨n,hn,rfl⟩,e n⟩

theorem succ_cases (n : M.obj) (hn : M.mem n M.omega) :
    n = M.empty ∨ ∃ i, M.mem i M.omega ∧ n = M.succ i := by
  have v : IU823FO.D (base M) (fun x => x = M.empty ∨
      ∃ i, M.mem i M.omega ∧ x = M.succ i) := by
    apply IU823FO.D.or ((rootV M).eq (V.const _))
    apply IU823FO.D.ex
    exact ((V.last _).mem (V.const _)).and
      ((rootV M).up.eq ((V.last _).pair ((V.last _).pair (V.last _))).su)
  obtain ⟨a,h⟩ := sep M.omega v
  have ind : M.inductiveSet a := by
    refine ⟨(h _).mpr ⟨M.infinity.1.1,.inl rfl⟩,fun x hx => ?_⟩
    have k := ((h _).mp hx).1
    exact (h _).mpr ⟨M.infinity.1.2 _ k,.inr ⟨x,k,rfl⟩⟩
  exact ((h _).mp (M.infinity.2 a ind _ hn)).2

theorem succ_inj : Injective M.succ := by
  intro a b eq
  have k (x) := (succ_mem M x x).mpr (.inr rfl)
  have u : M.mem a (M.succ b) := by rw [← eq]; exact k a
  have v : M.mem b (M.succ a) := by rw [eq]; exact k b
  by_contra ne
  have ab := ((succ_mem M _ _).mp u).resolve_right ne
  have ba := ((succ_mem M _ _).mp v).resolve_right (Ne.symm ne)
  have ha := (M.pair_spec a b a).mpr (.inl rfl)
  have hb := (M.pair_spec a b b).mpr (.inr rfl)
  obtain ⟨w,hw,e⟩ := M.foundation (M.pair a b) (fun f => M.empty_spec _ (f ▸ ha))
  rcases (M.pair_spec _ _ _).mp hw with rfl|rfl
  · exact e _ ba hb
  · exact e _ ab ha

theorem succ_ne (x) : M.succ x ≠ M.empty :=
  fun e => M.empty_spec x (by rw [← e]; exact (succ_mem M x x).mpr (.inr rfl))

theorem large_insert {a z : M.obj} (h : Large M a) (hz : M.sub z M.omega)
    (ne : ¬ M.mem z a) : Large M (M.sUnion (M.pair (M.singleton z) a)) := by
  let b := M.sUnion (M.pair (M.singleton z) a)
  have mem (w) : M.mem w b ↔ w = z ∨ M.mem w a := by
    unfold b
    rw [join_pair,Sets.singleton,M.pair_spec,or_self]
  obtain ⟨sub,g,_,rng,inj,onto⟩ := h
  let f (x) := if x = z then M.empty else M.succ (read M g x)
  have v : V (base M) f := by
    let k := (V.const g).rd (rootV M)
    exact V.ite ((rootV M).eq (V.const _)) (V.const _) (k.pair (k.pair k)).su
  refine large_of M (A:=b) ?_ v ?_ ?_ ?_
  · intro x hx
    rcases (mem _).mp hx with rfl|k
    · exact (M.power_spec _ _).mpr hz
    · exact sub x k
  · intro x hx
    unfold f
    split
    · exact M.infinity.1.1
    next k => exact M.infinity.1.2 _ (rng x (((mem _).mp hx).resolve_left k))
  · intro x y hx hy eq
    unfold f at eq
    split_ifs at eq with k l l
    · exact k.trans l.symm
    · exact ((succ_ne M _) eq.symm).elim
    · exact ((succ_ne M _) eq).elim
    · exact inj _ _ (((mem _).mp hx).resolve_left k) (((mem _).mp hy).resolve_left l)
        (succ_inj M eq)
  · intro n hn
    rcases succ_cases M n hn with rfl|⟨i,hi,rfl⟩
    · exact ⟨z,(mem _).mpr (.inl rfl),by simp [f]⟩
    · obtain ⟨x,hx,e⟩ := onto _ hi
      have xz : x ≠ z := fun w => ne (w ▸ hx)
      exact ⟨x,(mem _).mpr (.inr hx),by simp [f,xz,e]⟩

theorem extend_finite {a : M.obj} (h : Large M a) (S : Set M.obj)
    (k : S.Finite) (sub : ∀ x ∈ S, M.sub x M.omega) :
    ∃ b, Large M b ∧ ∀ x, M.mem x b ↔ M.mem x a ∨ x ∈ S := by
  induction S, k using Set.Finite.induction_on with
  | empty => exact ⟨a,h,fun x => by simp⟩
  | @insert z S _ _ ih =>
    obtain ⟨b,hb,mem⟩ := ih (fun x hx => sub _ (.inr hx))
    by_cases t : M.mem z b
    · refine ⟨b,hb,fun x => ?_⟩
      have l := (mem z).mp t
      rw [mem,mem_insert_iff]
      grind
    · refine ⟨_,large_insert M hb (sub z (mem_insert _ _)) t,fun x => ?_⟩
      rw [join_pair,Sets.singleton,M.pair_spec,or_self,mem,mem_insert_iff]
      tauto

theorem not_singleton (n : ℕ) (i : M.obj) : num M (n+2) ≠ M.singleton i := by
  intro eq
  have a : M.mem (num M n) (num M (n+2)) :=
    (succ_mem M _ _).mpr (.inl ((succ_mem M _ _).mpr (.inr rfl)))
  have b : M.mem (num M (n+1)) (num M (n+2)) := (succ_mem M _ _).mpr (.inr rfl)
  rw [eq,Sets.singleton,M.pair_spec,or_self] at a b
  have := num_inj M (a.trans b.symm)
  omega

/-- Every external finite tuple has a simultaneous internal representative
consisting of countably infinite sets. The universal column is already
in the closed shape. -/
theorem encode_large {ι : Type} [Finite ι] (s : ι → IU321.Xh) :
    ∃ t : ι → M.obj, (∀ i, Large M (t i)) ∧ closed M t = IU321.shape s := by
  obtain ⟨a,ha,h⟩ := base_set M
  obtain ⟨f,inj⟩ := Countable.exists_injective_nat (Set ι)
  let code (U) := num M (f U + 2)
  have ic : Injective code := fun _ _ e => inj (Nat.add_right_cancel (num_inj M e))
  let S := IU321.shape s
  let T (i) := code '' {U ∈ S | i ∈ U}
  have sub (i) : ∀ x ∈ T i, M.sub x M.omega := by
    rintro _ ⟨U,_,rfl⟩
    exact num_sub M _
  choose t k ht using fun i => extend_finite M ha (T i) ((Set.toFinite _).image _) (sub i)
  have spec (w : M.obj) (i : ι) : M.mem w (t i) ↔
      M.mem w a ∨ ∃ U ∈ S, w = code U ∧ i ∈ U := by
    rw [ht]
    simp only [T,mem_image,mem_ofPred_eq]
    grind
  have col (U : Set ι) (hu : U ∈ S) :
      {i | M.mem (code U) (t i)} = U := by
    have miss : ¬ M.mem (code U) a := by
      intro l
      obtain ⟨i,_,e⟩ := (h _).mp l
      exact not_singleton M _ _ e
    ext i
    simp [spec,ic.eq_iff,hu,miss]
  refine ⟨t,k,Subset.antisymm ?_ ?_⟩
  · intro U hu
    apply hu _ (IU321.bottom_mem s) (IU321.top_mem s) (fun _ _ => IU321.inter_mem)
    intro w
    by_cases c : M.mem w a
    · suffices {i | M.mem w (t i)} = (Set.univ : Set ι) by rw [this]; exact IU321.top_mem _
      ext i
      simp [spec,c]
    by_cases l : ∃ V ∈ S, w = code V
    · obtain ⟨V,hV,rfl⟩ := l
      rw [col _ hV]
      exact hV
    · have emp : {i | M.mem w (t i)} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨V,hV,e,_⟩ := ((spec w i).mp hi).resolve_left c
        exact l ⟨V,hV,e⟩
      rw [emp]
      exact IU321.bottom_mem _
  · intro U hu
    exact fun u _ _ _ c => (col U hu) ▸ c (code U)

/-- All fifteen internal graphs have pairwise distinct equality patterns
on literal pairs of countably infinite sets, already before thinning. -/
theorem infinite_distinct {r s : Rule}
    (H : ∀ p q, M.mem p (pairs M (space M)) → M.mem q (pairs M (space M)) →
      (actual M r p = actual M r q ↔ actual M s p = actual M s q)) : r = s := by
  apply key_injective
  intro p q
  obtain ⟨t,h,k⟩ := encode_large M (IU321.joint p q)
  let x := t ∘ Sum.inl
  let y := t ∘ Sum.inr
  have e : closed M (joint M x y) = IU321.shape (IU321.joint p q) := by
    rw [show joint M x y = t from funext fun i => by cases i <;> rfl]
    exact k
  have hx : M.mem (upair M x) (pairs M (space M)) :=
    (mem_pairs M _ _).mpr ⟨_,_,(mem_space M _).mpr (h (.inl 0)),(mem_space M _).mpr (h (.inl 1)),
      fun a => (by decide : (0 : Fin 2) ≠ 1)
        (p.injective (Subtype.ext ((rows M k _ _).mp a))),rfl⟩
  have hy : M.mem (upair M y) (pairs M (space M)) :=
    (mem_pairs M _ _).mpr ⟨_,_,(mem_space M _).mpr (h (.inr 0)),(mem_space M _).mpr (h (.inr 1)),
      fun a => (by decide : (0 : Fin 2) ≠ 1)
        (q.injective (Subtype.ext ((rows M k _ _).mp a))),rfl⟩
  exact (compare_keys M r e).symm.trans ((H _ _ hx hy).trans (compare_keys M s e))

end IU322.Internal
