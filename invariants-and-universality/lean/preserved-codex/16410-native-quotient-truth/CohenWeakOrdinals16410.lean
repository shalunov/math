import CohenQuotientZFConstants16410

/-! Internal omega-cardinality and ordinal comparison using only
ordinary quotient axioms, before assigning any aleph constants. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000

namespace IU16410.CohenRealization.Weak
variable {M : Sets.{0}}

theorem weak_map_fields (law : ValOperations M) {A B f x y : M.obj} (map : M.Map f A B)
    (entry : M.atPair f x y) : M.mem x A ∧ M.mem y B ∧ M.app f x = y := by
  obtain ⟨z,hz,eq⟩ := map.1 _ entry
  obtain ⟨rfl,e⟩ := law.ordered_injective eq
  exact ⟨hz,e.symm ▸ (map.2 x hz).1,e.symm⟩

theorem weak_mem_succ (law : Fragment M) (a x : M.obj) :
    M.mem x (M.succ a) ↔ M.mem x a ∨ x = a :=
  adjoin_iff law a a x

private theorem dSucc (law : Fragment M) (i j : Nat) :
    D M (fun s => s i = M.succ (s j)) := by
  have h : D M (fun s => ∀ x, M.mem x (s i) ↔ M.mem x (s j) ∨ x = s j) := by weak16410
  exact h.congr fun _ => ⟨fun eq => law.ext _ _ fun x => (eq x).trans (weak_mem_succ law _ _).symm,
    fun eq x => eq.symm ▸ weak_mem_succ law _ x⟩

private def RawInjection (M : Sets.{0}) (A B f : M.obj) :=
  Graph M A B f ∧ ∀ x y z, M.atPair f x z → M.atPair f y z → x = y

private theorem dRawInjection (law : Fragment M) (A B f : Nat) :
    D M (fun s => RawInjection M (s A) (s B) (s f)) := by
  unfold RawInjection
  apply D.both (D.graph law.toValOperations A B f)
  apply D.every
  apply D.every
  apply D.every
  exact (D.atPair law.toValOperations (f+3) 2 0).imp
    ((D.atPair law.toValOperations (f+3) 1 0).imp (D.equal M 2 1))

private theorem at_most_raw (law : Fragment M) (A B : M.obj) :
    M.AtMost A B ↔ ∃ f, RawInjection M A B f := by
  constructor
  · rintro ⟨f,map,h⟩
    refine ⟨f,⟨?_,?_⟩,?_⟩
    · intro z hz
      obtain ⟨x,hx,e⟩ := map.1 z hz
      exact ⟨x,_,hx,(map.2 x hx).1,e⟩
    · intro x hx
      exact ⟨_,(map.2 x hx).2,fun y p => (weak_map_fields law.toValOperations map p).2.2.symm⟩
    · intro x y z px py
      obtain ⟨hx,_,ex⟩ := weak_map_fields law.toValOperations map px
      obtain ⟨hy,_,ey⟩ := weak_map_fields law.toValOperations map py
      exact h x y hx hy (ex.trans ey.symm)
  · rintro ⟨f,g,h⟩
    have map := g.toMap law.toValOperations
    exact ⟨f,map,fun x y hx hy e => h _ _ _ ((map.2 x hx).2) (e.symm ▸ (map.2 y hy).2)⟩

private def Squeeze (M : Sets.{0}) : Relation M :=
  fun s x y => ∃ z, M.atPair (s 0) x z ∧
    (z = s 1 ∧ y = s 2 ∨ z ≠ s 1 ∧ y = z)

private theorem dSqueeze (law : Fragment M) : Coded M (Squeeze M) := by
  intro ι x y
  unfold Squeeze
  apply D.some
  exact (D.atPair law.toValOperations (ι 0+1) (x+1) 0).both
    (((D.equal M 0 (ι 1+1)).both (D.equal M (y+1) (ι 2+1))).either
      ((D.equal M 0 (ι 1+1)).neg.both (D.equal M (y+1) 0)))

/-- Delete the top source and target without assuming Choice by composing
with the explicit swap of the one possibly hit top target. -/
private theorem remove_successor (law : Fragment M) {n : M.obj}
    (h : M.AtMost (M.succ (M.succ n)) (M.succ n)) : M.AtMost (M.succ n) n := by
  let m := M.succ n
  have self : M.mem m (M.succ m) := (weak_mem_succ law _ _).mpr (.inr rfl)
  obtain ⟨f,hf,inj⟩ := h
  let v := M.app f m
  let pars := push f (push n (env v))
  have orig (x) (hx : M.mem x m) : M.mem x (M.succ m) :=
    (weak_mem_succ law _ _).mpr (.inl hx)
  have total (x) (hx : M.mem x m) : ∃! y, Squeeze M pars x y := by
    have p := (hf.2 x (orig x hx)).2
    by_cases e : M.app f x = n
    · refine ⟨v,⟨_,p,.inl ⟨e,rfl⟩⟩,?_⟩
      rintro y ⟨z,q,t⟩
      have l := (weak_map_fields law.toValOperations hf q).2.2
      subst z
      exact t.elim And.right (fun t => (t.1 e).elim)
    · refine ⟨_,⟨_,p,.inr ⟨e,rfl⟩⟩,?_⟩
      rintro y ⟨z,q,t⟩
      have l := (weak_map_fields law.toValOperations hf q).2.2
      subst z
      exact t.elim (fun t => (e t.1).elim) And.right
  have bound (x y) (hx : M.mem x m) (h : Squeeze M pars x y) : M.mem y n := by
    obtain ⟨z,p,eq|ne⟩ := h
    · obtain ⟨zm,rfl⟩ := eq
      rcases (weak_mem_succ law n v).mp (hf.2 m self).1 with h|vm
      · exact h
      · have eq := inj x m (orig x hx) self
          ((weak_map_fields law.toValOperations hf p).2.2.trans (zm.trans vm.symm))
        have bad : M.mem m m := by simpa only [eq] using hx
        exact (not_self law m bad).elim
    · obtain ⟨zm,rfl⟩ := ne
      exact ((weak_mem_succ law _ _).mp (weak_map_fields law.toValOperations hf p).2.1).elim id
        (fun e => (zm e).elim)
  obtain ⟨d,hd,read⟩ := functional_graph law m n (dSqueeze law) pars total bound
  have map := hd.toMap law.toValOperations
  refine ⟨d,map,fun x y hx hy eq => ?_⟩
  have rx := (read x hx _).mp (map.2 x hx).2
  have ry := (read y hy _).mp (map.2 y hy).2
  obtain ⟨z,p,t⟩ := rx
  obtain ⟨w,q,u⟩ := ry
  have zp := (weak_map_fields law.toValOperations hf p).2.2
  have wq := (weak_map_fields law.toValOperations hf q).2.2
  rcases t with ⟨zm,xv⟩|⟨_,xz⟩ <;> rcases u with ⟨wm,yv⟩|⟨_,yw⟩
  · exact inj x y (orig x hx) (orig y hy) (zp.trans (zm.trans (wm.symm.trans wq.symm)))
  · have e : y = m := inj y m (orig y hy) self (wq.trans (yw.symm.trans (eq.symm.trans xv)))
    have bad : M.mem m m := by simpa only [e] using hy
    exact (not_self law m bad).elim
  · have e : x = m := inj x m (orig x hx) self (zp.trans (xz.symm.trans (eq.trans yv)))
    have bad : M.mem m m := by simpa only [e] using hx
    exact (not_self law m bad).elim
  · exact inj x y (orig x hx) (orig y hy)
      (zp.trans (xz.symm.trans (eq.trans (yw.trans wq.symm))))

private theorem internal_induction (law : Fragment M)
    (omega : M.inductiveSet M.omega ∧ ∀ a, M.inductiveSet a → M.sub M.omega a)
    (s : Nat → M.obj) (R : (Nat → M.obj) → Prop) (d : D M R)
    (zero : R (push M.empty s))
    (step : ∀ x, M.mem x M.omega → R (push x s) → R (push (M.succ x) s)) :
    ∀ x, M.mem x M.omega → R (push x s) := by
  obtain ⟨B,code⟩ := cut law M.omega s R d
  have ind : M.inductiveSet B := by
    refine ⟨(code _).mpr ⟨omega.1.1,zero⟩,?_⟩
    intro x hx
    obtain ⟨xw,h⟩ := (code x).mp hx
    exact (code _).mpr ⟨omega.1.2 _ xw,step x xw h⟩
  exact fun x hx => ((code x).mp (omega.2 B ind x hx)).2

private def InverseRelation (M : Sets.{0}) : Relation M :=
  fun s y x => M.atPair (s 0) x y

private theorem inverse_small (law : Fragment M) {A B f : M.obj}
    (map : M.Map f A B) (inj : M.InjOn f A) (onto : M.Onto f A B) :
    M.AtMost B A := by
  have d : Coded M (InverseRelation M) := by
    intro ι y x
    exact D.atPair law.toValOperations (ι 0) x y
  let s := env f
  have total (y) (hy : M.mem y B) : ∃! x, InverseRelation M s y x := by
    obtain ⟨x,hx,e⟩ := onto y hy
    refine ⟨x,e ▸ (map.2 x hx).2,?_⟩
    intro z p
    obtain ⟨hz,_,q⟩ := weak_map_fields law.toValOperations map p
    exact inj z x hz hx (q.trans e.symm)
  obtain ⟨g,graph,read⟩ := functional_graph law B A d s total
    (fun y x _ p => (weak_map_fields law.toValOperations map (x := x) (y := y) p).1)
  have gm := graph.toMap law.toValOperations
  refine ⟨g,gm,?_⟩
  intro x y hx hy e
  have p := (read x hx _).mp (gm.2 x hx).2
  have q := (read y hy _).mp (gm.2 y hy).2
  exact ((weak_map_fields law.toValOperations map p).2.2).symm.trans
    ((congrArg (M.app f) e).trans (weak_map_fields law.toValOperations map q).2.2)

/-- The ordinary ZF fragment already proves that its least inductive
ordinal is a cardinal. There are no nonstandard-omega assumptions. -/
theorem weak_omega_card (law : Fragment M) (ord : M.Ordinal M.omega)
    (omega : M.inductiveSet M.omega ∧ ∀ a, M.inductiveSet a → M.sub M.omega a) :
    M.Card M.omega := by
  let R := fun (s : Nat → M.obj) => ∀ b, b = M.succ (s 0) →
    ¬ ∃ f, RawInjection M b (s 0) f
  have d : D M R := by
    unfold R
    apply D.every
    apply D.imp (dSucc law 0 1)
    apply D.neg
    apply D.some
    exact dRawInjection law 1 2 0
  have pigeon : ∀ n, M.mem n M.omega → ¬ M.AtMost (M.succ n) n := by
    have h := internal_induction law omega (env M.omega) R d (by
      change ∀ b, b = M.succ M.empty → ¬ ∃ f, RawInjection M b M.empty f
      rintro _ rfl ⟨f,graph,_⟩
      obtain ⟨y,ay,_⟩ := graph.2 _ ((weak_mem_succ law _ _).mpr (.inr rfl))
      exact law.empty_spec y (graph.fields law.toValOperations ay).2) (by
        intro n _ ih
        change ∀ b, b = M.succ n → ¬ ∃ f, RawInjection M b n f at ih
        change ∀ b, b = M.succ (M.succ n) → ¬ ∃ f, RawInjection M b (M.succ n) f
        rintro _ rfl huge
        exact ih _ rfl ((at_most_raw law _ _).mp (remove_successor law ((at_most_raw law _ _).mpr huge))))
    exact fun n hn p => h n hn _ rfl ((at_most_raw law _ _).mp p)
  refine ⟨ord,?_⟩
  rintro n hn ⟨f,hm,inj,onto⟩
  obtain ⟨r,rm,ri⟩ := inverse_small law hm inj onto
  have sub (x) (hx : M.mem x (M.succ n)) : M.mem x M.omega :=
    ((weak_mem_succ law _ _).mp hx).elim (ord.1 n hn x) (fun eq => eq.symm ▸ hn)
  let G := fun (s : Nat → M.obj) (x y : M.obj) => M.atPair (s 0) x y
  have dG : Coded M G := fun ι x y => D.atPair law.toValOperations (ι 0) x y
  have every (x) (hx : M.mem x (M.succ n)) : ∃! y, G (env r) x y :=
    ⟨_,(rm.2 x (sub x hx)).2,fun y q => (weak_map_fields law.toValOperations rm q).2.2.symm⟩
  obtain ⟨b,graph,read⟩ := functional_graph law (M.succ n) n dG (env r) every
    (fun x y _ q => (weak_map_fields law.toValOperations rm (x := x) (y := y) q).2.1)
  have map := graph.toMap law.toValOperations
  apply pigeon n hn
  refine ⟨b,map,fun x y hx hy eq => ?_⟩
  have px := (read x hx _).mp (map.2 x hx).2
  have py := (read y hy _).mp (map.2 y hy).2
  exact ri _ _ (sub x hx) (sub y hy)
    ((weak_map_fields law.toValOperations rm px).2.2.trans
      (eq.trans (weak_map_fields law.toValOperations rm py).2.2.symm))

private theorem ordinal_in_mem {a b : M.obj} (h : M.Ordinal b) (ab : M.mem a b) :
    M.Ordinal a :=
  ⟨h.2.1 _ ab,fun _ hx => h.2.1 _ (h.1 _ ab _ hx),
    fun _ _ hx hy => h.2.2 _ _ (h.1 _ ab _ hx) (h.1 _ ab _ hy)⟩

private theorem ordinal_difference (law : Fragment M) {u v : M.obj}
    (ov : M.Ordinal v) (n : ¬ M.sub v u) :
    ∃ x, M.mem x v ∧ ¬ M.mem x u ∧ M.sub x u := by
  obtain ⟨D,hD⟩ := cut law v (env u) (fun s => ¬ M.mem (s 0) (s 1)) ((Weak.D.atom M 0 1).neg)
  have read (x) : M.mem x D ↔ M.mem x v ∧ ¬ M.mem x u := hD x
  have ne : D ≠ M.empty := fun e => n (fun x hx => Classical.byContradiction
    fun xu => law.empty_spec x (e ▸ (read x).mpr ⟨hx,xu⟩))
  obtain ⟨x,hx,min⟩ := law.foundation D ne
  obtain ⟨xv,xu⟩ := (read x).mp hx
  exact ⟨x,xv,xu,fun y yx => Classical.byContradiction fun yu =>
    min y yx ((read y).mpr ⟨ov.1 x xv y yx,yu⟩)⟩

private theorem ordinal_subset_or_mem (law : Fragment M) {a b : M.obj}
    (ha : M.Ordinal a) (hb : M.Ordinal b) : M.sub b a ∨ M.mem a b := by
  by_cases h : M.sub b a
  · exact .inl h
  right
  obtain ⟨x,xb,xa,sub⟩ := ordinal_difference law hb h
  suffices h : M.sub a x by
    have eq := law.ext a x (fun z => ⟨h z,sub z⟩)
    exact eq.symm ▸ xb
  by_contra n
  obtain ⟨y,ya,yx,sy⟩ := ordinal_difference law ha n
  have xy : M.sub x y := by
    intro z zx
    rcases ha.2.2 z y (sub z zx) ya with t|t|t
    · exact (yx (t ▸ zx)).elim
    · exact t
    · exact (yx (hb.2.1 x xb z zx y t)).elim
  have eq := law.ext x y (fun z => ⟨xy z,sy z⟩)
  exact xa (eq.symm ▸ ya)

/-- Comparability of actual ordinals, without an expanded ZFC model. -/
theorem weak_compare_ord (law : Fragment M) {a b : M.obj}
    (ha : M.Ordinal a) (hb : M.Ordinal b) : a = b ∨ M.mem a b ∨ M.mem b a := by
  rcases ordinal_subset_or_mem law ha hb with ba|ab
  · rcases ordinal_subset_or_mem law hb ha with ab|ba'
    · exact .inl (law.ext _ _ fun x => ⟨ab x,ba x⟩)
    · exact .inr (.inr ba')
  · exact .inr (.inl ab)

end IU16410.CohenRealization.Weak

#print axioms IU16410.CohenRealization.Weak.weak_omega_card
#print axioms IU16410.CohenRealization.Weak.weak_compare_ord
