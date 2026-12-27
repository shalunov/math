import DefSets16410
/-! Closure under two uniformly coded binary operations. The size
argument runs on the given model's omega, including nonstandard indices. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {X : Type} {C : M.Ctx X} {a b : X → M.obj}
  {A S k : M.obj} {F G : M.obj → M.obj → M.obj}

theorem image_df {op : X → M.obj → M.obj → M.obj}
    (s : DF C a) (u : DF C b)
    (d : DF (bindC (bindC (bindC C))) (fun z => op z.1.1.1 z.1.2 z.2))
    (v : ∀ z, Bin M (op z)) :
    DF C (fun z => image M (a z) (b z) (op z)) := by
  apply sep_df s (fun z p => ∃ x y, M.mem x (b z) ∧ M.mem y (b z) ∧ p=op z x y)
  · apply DP.some;apply DP.some
    exact (DP.mem DF.here1 u.up.up.up).both
      ((DP.mem (DF.here _) u.up.up.up).both (DP.eq DF.here2 d))
  · intro z;apply DP.some;apply DP.some;apply DP.both; · stage16410
    apply DP.both; · stage16410
    exact DP.eq DF.input2 (v z DF.here1 (DF.here _))

def step (M : ZFCModel.{0}) (S : M.obj) (F G : M.obj → M.obj → M.obj) (T : M.obj) :=
  join M T (join M (image M S T F) (image M S T G))

def closed (M : ZFCModel.{0}) (S : M.obj) (F G : M.obj → M.obj → M.obj) (T : M.obj) :=
  M.sub (step M S F G T) T

theorem step_df (f : Bin M F) (g : Bin M G) (s : DF C a) (u : DF C b) :
    DF C (fun z => step M (a z) F G (b z)) :=
  join_df u (join_df (image_df (op := fun _ => F) s u (f DF.here1 (DF.here _)) (fun _ => f))
    (image_df (op := fun _ => G) s u (g DF.here1 (DF.here _)) (fun _ => g)))

theorem step_sub {T} (f : Bin M F) (g : Bin M G) (t : M.sub T S) :
    M.sub (step M S F G T) S := by
  intro x h
  rcases (join_iff M _ _ _).mp h with a|a
  · exact t _ a
  rcases (join_iff M _ _ _).mp a with b|b
  · exact ((image_iff f x).mp b).1
  exact ((image_iff g x).mp b).1

theorem step_bound {T} (f : Bin M F) (g : Bin M G) (h : M.InfiniteCard k) (u : M.AtMost T k) :
    M.AtMost (step M S F G T) k :=
  join_bound h u (join_bound h (image_bound f h u) (image_bound g h u))

theorem small_closure (f : Bin M F) (g : Bin M G)
    (a : M.sub A S) (h : M.InfiniteCard k) (u : M.AtMost A k) :
    ∃ T, M.sub T S ∧ M.sub A T ∧ closed M S F G T ∧ M.AtMost T k := by
  obtain ⟨v,m,r⟩ := M.func (M.power S) (M.power S) (step M S F G)
    (step_df f g (DF.const _ _) (DF.input M))
    (fun _ b => (M.laws.power_spec _ _).mpr (step_sub f g ((M.laws.power_spec _ _).mp b)))
  obtain ⟨w,n,t⟩ := M.iterate m ((M.laws.power_spec S A).mpr a)
  let B (i : M.N) := M.ev w i.val
  have sub (i : M.N) : M.sub (B i) S := (M.laws.power_spec _ _).mp (ev_mem n i.nat)
  have zero : B 0=A := (ev_map n M.laws.infinity.1.1).trans (map_at n t.1)
  have next (i : M.N) : B i.next=step M S F G (B i) := by
    unfold B
    rw [ev_map n i.next.nat,ev_map n i.nat,← r _ (n.2 _ i.nat).1,ev_map m (n.2 _ i.nat).1]
    exact M.run_eval m n t i.val i.nat
  have mono (i j : M.N) (l : i ≤ j) : M.sub (B i) (B j) := by
    obtain ⟨d,rfl⟩ := N.gap l
    refine N.ind (P := fun d => M.sub (B i) (B (i+d))) (by unfold B;ev16410) ?_ ?_ d
    · rw [add_zero]; exact fun _ q => q
    · intro k ih;rw [N.addS,next]
      exact fun _ q => (join_iff M _ _ _).mpr (.inl (ih _ q))
  have size (i : M.N) : M.AtMost (B i) k := by
    refine N.ind (P := fun d => M.AtMost (B d) k)
      (by unfold B;apply DP.bound <;> ev16410) (zero.symm ▸ u) ?_ i
    intro j ih;rw [next];exact step_bound f g h ih
  obtain ⟨T,b⟩ := M.defineSet S (fun z => ∃ i, M.mem i M.omega ∧ M.mem z (M.ev w i)) (by stage16410)
  have inc (i : M.N) : M.sub (B i) T := fun _ p => (b _).mpr ⟨sub i _ p,_,i.nat,p⟩
  have pair {x y} (p : M.mem x T) (q : M.mem y T) : ∃ i : M.N, M.mem x (B i) ∧ M.mem y (B i) := by
    obtain ⟨_,a,m,e⟩ := (b _).mp p
    obtain ⟨_,c,o,j⟩ := (b _).mp q
    let i : M.N := ⟨a,m⟩
    let l : M.N := ⟨c,o⟩
    exact ⟨max i l,mono i _ (le_max_left _ _) _ e,mono l _ (le_max_right _ _) _ j⟩
  refine ⟨T,fun _ p => ((b _).mp p).1,zero ▸ inc 0,?_,?_⟩
  · intro p q
    rcases (join_iff M _ _ _).mp q with l|l
    · exact l
    rcases (join_iff M _ _ _).mp l with z|z
    · obtain ⟨s,x,y,v,u,e⟩ := (image_iff f _).mp z
      obtain ⟨i,p,q⟩ := pair v u
      apply inc i.next
      rw [next,step,join_iff,join_iff]
      exact .inr (.inl ((image_iff f _).mpr ⟨s,x,y,p,q,e⟩))
    · obtain ⟨s,x,y,v,u,e⟩ := (image_iff g _).mp z
      obtain ⟨i,p,q⟩ := pair v u
      apply inc i.next
      rw [next,step,join_iff,join_iff]
      exact .inr (.inr ((image_iff g _).mpr ⟨s,x,y,p,q,e⟩))
  · obtain ⟨R,o⟩ := M.defineRel M.omega T (fun i z => M.mem z (M.ev w i)) (by stage16410)
    apply cover_bound (r := R) h (sub_bound (inf_sub h))
    · intro x hx
      obtain ⟨_,i,hi,j⟩ := (b _).mp hx
      exact ⟨i,hi,(o.2 _ _ hi hx).mpr j⟩
    · intro i hi L e
      exact ZFCModel.trans (sub_bound (fun x q => (o.2 _ _ hi ((e x).mp q).1).mp ((e x).mp q).2))
        (size ⟨i,hi⟩)

end IU16410.Construct
