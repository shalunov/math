import IU311Avoid
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

variable {a b c d g : M.obj}

def adjoin (M : Model.{u}) (a x : M.obj) := plusSet M a (M.singleton x)

theorem adjoin_iff (a x y : M.obj) : M.mem y (adjoin M a x) ↔ M.mem y a ∨ y = x := by
  rw [adjoin,plus_mem,singleton_iff]

theorem mem_succ (i : N M) (y : M.obj) :
    M.mem y (S i).v ↔ M.mem y i.v ∨ y = i.v := adjoin_iff _ _ _

theorem Small.subset (ha : Small M a) (hb : M.sub b a) : Small M b := by
  obtain ⟨n,f,_,hin,hf⟩ := ha
  obtain ⟨g,hg,he⟩ := map_exists b (f:=read M f) (by obj311)
  refine ⟨n,g,hg,?_,?_⟩
  · intro i j hi hj e
    rw [he _ hi,he _ hj] at e
    exact hin i j (hb _ hi) (hb _ hj) e
  · intro i hi
    rw [he _ hi]
    exact hf i (hb i hi)

theorem Small.add (ha : Small M a) (x : M.obj) : Small M (adjoin M a x) := by
  obtain ⟨n,f,_,hin,hf⟩ := ha
  obtain ⟨g,hg,he⟩ := map_exists (adjoin M a x)
    (f:=fun y => if y = x then n.v else read M f y) (by apply V.ite <;> obj311)
  refine ⟨S n,g,hg,?_,?_⟩
  · intro i j hi hj e
    rw [he _ hi,he _ hj] at e
    by_cases ei : i = x
    · by_cases ej : j = x
      · exact ei.trans ej.symm
      · rw [ite_eq_left ei,ite_eq_right ej] at e
        exact (ir n (show M.mem n.v n.v from e.symm ▸ hf j (((adjoin_iff _ _ _).mp hj).resolve_right ej))).elim
    · have ki := ((adjoin_iff _ _ _).mp hi).resolve_right ei
      by_cases ej : j = x
      · rw [ite_eq_right ei,ite_eq_left ej] at e
        exact (ir n (show M.mem n.v n.v from e ▸ hf i ki)).elim
      · rw [ite_eq_right ei,ite_eq_right ej] at e
        exact hin _ _ ki (((adjoin_iff _ _ _).mp hj).resolve_right ej) e
  · intro i hi
    rw [he _ hi,mem_succ]
    split
    · exact .inr rfl
    · rename_i ei
      exact .inl (hf i (((adjoin_iff _ _ _).mp hi).resolve_right ei))

/-- Definable induction on an arbitrary internally finite set. -/
theorem Small.induct {P : M.obj → Prop} (ha : Small M a) (hd : D (base M) P)
    (hz : P M.empty)
    (step : ∀ b, M.sub b a → P b → ∀ x, M.mem x a → ¬ M.mem x b → P (adjoin M b x)) :
    P a := by
  obtain ⟨n,f,_,hin,hf⟩ := ha
  let s (i : N M) := cut M a (fun y => M.mem (read M f y) i.v)
  have spec (i) (y) : M.mem y (s i) ↔ M.mem y a ∧ M.mem (read M f y) i.v :=
    mem_cut _ (by obj311) _
  have e : s n = a := M.ext _ _ fun x => (spec _ _).trans ⟨And.left,fun h => ⟨h,hf _ h⟩⟩
  rw [← e]
  apply D.ind (r:=fun i => P (s i)) _ _ _ n
  · have h : D (base M).up (fun t => P t.2) := by
      apply D.pull (r:=Prod.snd) hd
      intro g hg
      rcases hg with rfl | ⟨v,rfl⟩
      · exact .inl rfl
      · exact Ctx.param _ _
    have aux := D.ex (r:=fun x y => y = s (asN M x) ∧ P y)
      (D.and (by unfold s; obj311) h)
    exact aux.congr fun x => ⟨fun ⟨y,e,hp⟩ => e ▸ hp,fun hp => ⟨_,rfl,hp⟩⟩
  · have h : s 0 = M.empty := by
      apply M.ext
      intro y
      rw [spec]
      exact ⟨fun h => (M.empty_spec _ h.2).elim,fun h => (M.empty_spec _ h).elim⟩
    rwa [h]
  intro i ih
  by_cases h : ∃ x, M.mem x a ∧ read M f x = i.v
  · obtain ⟨x,hx,ex⟩ := h
    have h' : s (S i) = adjoin M (s i) x := by
      apply M.ext
      intro y
      rw [spec,mem_succ,adjoin_iff,spec]
      constructor
      · rintro ⟨hy,hy'|eq⟩
        · exact .inl ⟨hy,hy'⟩
        · exact .inr (hin _ _ hy hx (eq.trans ex.symm))
      · rintro (⟨hy,hy'⟩|rfl)
        · exact ⟨hy,.inl hy'⟩
        · exact ⟨hx,.inr ex⟩
    rw [h']
    refine step _ (fun y hy => ((spec _ y).mp hy).1) ih x hx fun hn => ?_
    have hh := ((spec _ _).mp hn).2
    rw [ex] at hh
    exact ir i hh
  · have h' : s (S i) = s i := by
      apply M.ext
      intro y
      rw [spec,mem_succ,spec]
      exact and_congr_right fun hy => or_iff_left fun h' => h ⟨_,hy,h'⟩
    rwa [h']


theorem Small.union (ha : Small M a) (hb : Small M b) : Small M (plusSet M a b) := by
  apply hb.induct (P:=fun t => Small M (plusSet M a t))
  · unfold plusSet
    obj311
  · exact ha.subset fun y hy => ((plus_mem _ _ _ _).mp hy).resolve_right (M.empty_spec y)
  intro t _ ih x _ _
  apply (ih.add x).subset
  intro y hy
  rw [adjoin_iff,plus_mem]
  rw [plus_mem,adjoin_iff] at hy
  exact or_assoc.mpr hy

theorem Small.image {f : M.obj → M.obj} (ha : Small M a) (hf : V (base M) f)
    {b : M.obj} (hb : ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ f x = y) :
    Small M b := by
  obtain ⟨g,_,hg⟩ := map_exists a hf
  have aux : ∃ s, Small M s ∧ ∀ i, M.mem i a → M.mem (read M g i) s := by
    apply ha.induct (P:=fun t => ∃ s, Small M s ∧ ∀ i, M.mem i t → M.mem (read M g i) s)
    · obj311
    · exact ⟨_,small_empty M,fun i hi => (M.empty_spec _ hi).elim⟩
    rintro t _ ⟨s,hs,h⟩ x _ _
    refine ⟨_,hs.add (read M g x),fun i hi => (adjoin_iff _ _ _).mpr ?_⟩
    rcases (adjoin_iff _ _ _).mp hi with hi|rfl
    · exact .inl (h _ hi)
    · exact .inr rfl
  obtain ⟨s,hs,h⟩ := aux
  apply hs.subset
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (hb y).mp hy
  rw [← hg x hx]
  exact h x hx

theorem Small.flatten (ha : Small M a) (h : ∀ i, M.mem i a → Small M i) :
    Small M (M.sUnion a) := by
  apply ha.induct (P:=fun t => Small M (M.sUnion t))
  · obj311
  · apply (small_empty M).subset
    intro i hi
    obtain ⟨j,hj,_⟩ := (M.union_spec _ _).mp hi
    exact (M.empty_spec _ hj).elim
  intro t _ ih x hx _
  apply (ih.union (h x hx)).subset
  intro i hi
  obtain ⟨j,hj,hji⟩ := (M.union_spec _ _).mp hi
  apply (plus_mem _ _ _ _).mpr
  rcases (adjoin_iff _ _ _).mp hj with hj|rfl
  · exact .inl ((M.union_spec _ _).mpr ⟨_,hj,hji⟩)
  · exact .inr hji

/-- Avoid every member of a finite model set along an injective run.
No assumption on a standard bound for the forbidden set. -/
theorem Small.bound (ha : Small M a) (f : N M → M.obj)
    (hf : V (base M) (fun x => f (asN M x)))
    (hin : ∀ i j, f i = f j → i = j) :
    ∃ n : N M, ∀ j, n ≤ j → ¬ M.mem (f j) a := by
  obtain ⟨g,_,hg⟩ := map_exists M.omega hf
  have e (j : N M) : read M g j.v = f j := by rw [hg j.v j.ok,asN_v]
  have aux : ∃ n : N M, ∀ j : N M, ¬ j < n → ¬ M.mem (read M g j.v) a := by
    apply ha.induct (P:=fun t => ∃ n : N M, ∀ j : N M, ¬ j < n → ¬ M.mem (read M g j.v) t)
    · obj311
    · exact ⟨0,fun _ _ => M.empty_spec _⟩
    rintro t _ ⟨n,ih⟩ x _ _
    by_cases hx : ∃ i, f i = x
    · obtain ⟨i,rfl⟩ := hx
      obtain ⟨m,hm,hmi⟩ : ∃ m, n ≤ m ∧ i < m := by
        rcases split_lt i n with h|h
        · exact ⟨_,refl _,h⟩
        · exact ⟨S i,ll h (le_of_lt (next _)),next _⟩
      refine ⟨m,fun j hj hh => ?_⟩
      have eq := ((adjoin_iff _ _ _).mp hh).resolve_left (ih j fun h => hj (tll h hm))
      rw [e] at eq
      exact hj ((hin _ _ eq).symm ▸ hmi)
    · refine ⟨n,fun j hj hh => hx ⟨j,?_⟩⟩
      rw [← e]
      exact ((adjoin_iff _ _ _).mp hh).resolve_left (ih j hj)
  obtain ⟨n,hn⟩ := aux
  exact ⟨n,fun j hj => by rw [← e]; exact hn j (nlt hj)⟩

end IU311Internal
