import IU631AWindow
open IU16410 IU823FO IU633FO Classical
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU631Arbitrary
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {n k : N M} {A B D₀ K P X Y T U R F g f t x y z : M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000


theorem assemble {f : M.obj → M.obj} (d : V (base M) f)
    (a : ∀ i, M.mem i n.v → M.mem (f i) X)
    (inj : ∀ i j, M.mem i n.v → M.mem j n.v → f i = f j → i = j) :
    ∃ t, InjTuple M n X t ∧ ∀ i, M.mem i n.v → read M t i = f i := by
  obtain ⟨t,h,e⟩ := graph_exists_on n.v (B:=fun y => M.mem y X) d a
  have k (i) (hi : M.mem i n.v) := read_spec h (e i hi)
  exact ⟨t,⟨h,fun i j hi hj p => inj _ _ hi hj ((k i hi).symm.trans (p.trans (k j hj)))⟩,k⟩

theorem fresh (s : Size k X T) (e : Embeds M n.v X) (l : k < n) :
    ∃ x, M.mem x X ∧ ¬ M.mem x T := by
  apply Classical.byContradiction
  intro b
  have sub (x) (hx : M.mem x X) : M.mem x T := by
    apply Classical.byContradiction; intro h; exact b ⟨x,hx,h⟩
  obtain ⟨f,hf,j⟩ := e
  obtain ⟨g,m,i,_⟩ := (Equinumerous.symm s.2).reads
  obtain ⟨t,ht,_⟩ := assemble (n:=n) (X:=k.v)
    ((V.const g).rd ((V.const f).rd (V.root M)))
    (fun x hx => m _ (sub _ (atG hf hx).1))
    (fun x y hx hy p => j x y hx hy (i _ _ (sub _ (atG hf hx).1) (sub _ (atG hf hy).1) p))
  exact nlt (tuple_bound ht) l

theorem addOne (s : Size k X T) (hx : M.mem x X) (no : ¬ M.mem x T) :
    ∃ U, Size (S k) X U ∧ ∀ a, M.mem a U ↔ M.mem a T ∨ a = x := by
  obtain ⟨g,m,i,o⟩ := Equinumerous.reads s.2
  let f := fun a => if a = k.v then x else read M g a
  have d : V (base M) f := V.ite ((V.root M).eq (V.const _)) (V.const _) ((V.const _).rd (V.root M))
  let U := M.sUnion (M.pair T (M.pair x x))
  have u (a) : M.mem a U ↔ M.mem a T ∨ a = x := by
    simp [U,M.union_spec,M.pair_spec,or_and_right,exists_or]
  have step (a) (ha : M.mem a k.v) : f a = read M g a :=
    ite_eq_right (fun e => mem_irrefl M _ (e ▸ ha))
  have tip : f k.v = x := ite_eq_left rfl
  refine ⟨U,⟨fun a ha => ((u _).mp ha).elim (s.1 _) (fun e => e.symm ▸ hx),
    Equinumerous.of_definable d ?_ ?_ ?_⟩,u⟩
  · intro a ha
    rw [u]
    rcases (mem_succ M _ _).mp ha with h|rfl
    · rw [step _ h]; exact .inl (m _ h)
    · exact .inr tip
  · intro a b ha hb e
    rcases (mem_succ M _ _).mp ha with l|rfl <;> rcases (mem_succ M _ _).mp hb with r|rfl
    · rw [step _ l,step _ r] at e; exact i _ _ l r e
    · rw [step _ l,tip] at e; exact (no (e ▸ m _ l)).elim
    · rw [step _ r,tip] at e; exact (no (e.symm ▸ m _ r)).elim
    · rfl
  · intro a ha
    rcases (u _).mp ha with h|rfl
    · obtain ⟨b,hb,rfl⟩ := o _ h
      exact ⟨b,(mem_succ M _ _).mpr (.inl hb),step _ hb⟩
    · exact ⟨_,next k,tip⟩

theorem pad (e : Embeds M n.v X) (g : M.obj)
    (b : ∀ i, M.mem i n.v → M.mem (read M g i) X) :
    ∃ T, Size n X T ∧ ∀ i, M.mem i n.v → M.mem (read M g i) T := by
  apply D.ind (r:=fun k => k ≤ n → ∃ T, Size k X T ∧
    ∀ i, M.mem i k.v → M.mem (read M g i) T) _ _ _ n (refl _)
  · unfold Size Sets.sub Equinumerous graph ExistsUnique
    simp only [op_iff,app_iff]
    fo
  · intro _
    exact ⟨M.empty,⟨fun x h => (M.empty_spec x h).elim,(full_refl M M.empty).2⟩,
      fun i h => (M.empty_spec i h).elim⟩
  · intro m ih l
    have lt := Sle.mp l
    obtain ⟨T,s,u⟩ := ih (le_of_lt lt)
    obtain ⟨a,ha,na,hit⟩ : ∃ a, M.mem a X ∧ ¬ M.mem a T ∧
        (M.mem (read M g m.v) T ∨ read M g m.v = a) := by
      by_cases h : M.mem (read M g m.v) T
      · obtain ⟨a,ha,na⟩ := fresh s e lt
        exact ⟨a,ha,na,.inl h⟩
      exact ⟨_,b _ lt,h,.inr rfl⟩
    obtain ⟨U,d,j⟩ := addOne s ha na
    refine ⟨_,d,fun i hi => (j _).mpr ?_⟩
    rcases (mem_succ M _ _).mp hi with h|rfl
    · exact .inl (u i h)
    · exact hit

theorem insideNat (h : K = M.omega ∨ M.mem M.omega K) (k : (model M).ordinal K) :
    M.sub M.omega K := h.elim (fun e => by rw [e]; exact fun _ a => a) (fun e => (k.1 _ e).1)

theorem enough (n : N M) (s : M.sub M.omega K) (h : full M.mem B K) :
    Embeds M n.v B := by
  obtain ⟨f,d,i,j⟩ := full_map h
  exact Double.embed d (fun x hx => i _ (s x (nat_sub_omega n x hx)))
    (fun x y hx hy => j _ _ (s x (nat_sub_omega n x hx)) (s y (nat_sub_omega n y hy)))

end IU631Arbitrary
