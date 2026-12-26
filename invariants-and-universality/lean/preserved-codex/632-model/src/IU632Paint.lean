import IU632Fill

/-! Define the internal graph on injective tuples. The ordinal table and
its first three holes determine the applicable output uniquely. -/
open IU16410 IU823FO IU823FO.TraceP Classical
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}} {n : N M} {κ f g j t u T : M.obj}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

private theorem reads_holes (h : ReadsThree n κ t u T) : ThreeHoles n κ t := by
  obtain ⟨i,k,l,⟨a,b,c,d,e,r,_⟩,_⟩ := h
  exact ⟨i,k,l,a,b,c,d,e,r⟩

private theorem reads_unique {T' : M.obj} (h : ReadsThree n κ t u T)
    (k : ReadsThree n κ t u T') : T = T' := by
  obtain ⟨_,_,_,p,_,_,_,x,y,z,mem⟩ := h
  obtain ⟨_,_,_,q,_,_,_,x',y',z',mem'⟩ := k
  obtain ⟨rfl,rfl,rfl⟩ := first_unique p q
  obtain rfl := (op_inj (M:=M) (x.symm.trans x')).2
  obtain rfl := (op_inj (M:=M) (y.symm.trans y')).2
  obtain rfl := (op_inj (M:=M) (z.symm.trans z')).2
  exact M.ext _ _ fun a => (mem a).trans (mem' a).symm

private theorem reads_exists (r : Respects n κ (quot M) t u) (w : ThreeHoles n κ t) :
    ∃ T, ReadsThree n κ t u T ∧ triple M.mem (quot M) T := by
  obtain ⟨i,k,l,h⟩ := first_three w
  obtain ⟨x,hx,ex⟩ := r.free h.1
  obtain ⟨y,hy,ey⟩ := r.free h.2.1
  obtain ⟨z,hz,ez⟩ := r.free h.2.2.1
  let T := M.sUnion (M.pair (M.pair x x) (M.pair y z))
  have mem (a) : M.mem a T ↔ a = x ∨ a = y ∨ a = z := by
    simp only [T,M.union_spec,M.pair_spec,or_and_right,exists_or,exists_eq_left,or_self]
  refine ⟨T,⟨i,k,l,h,x,y,z,ex,ey,ez,mem⟩,?_,x,y,z,?_,?_,?_,mem⟩
  · intro a ha
    rcases (mem _).mp ha with rfl|rfl|rfl <;> assumption
  · rintro rfl
    exact h.2.2.2.1 (r.1.2 _ _ h.1.1 h.2.1.1 (ex.trans ey.symm))
  · rintro rfl
    exact h.2.2.2.2.1 (r.1.2 _ _ h.1.1 h.2.2.1.1 (ex.trans ez.symm))
  · rintro rfl
    exact h.2.2.2.2.2.1 (r.1.2 _ _ h.2.1.1 h.2.2.1.1 (ey.trans ez.symm))

private def fromTriple (M : Model.{u}) (f y q r : M.obj) :=
  if y = M.empty then leftTag M q else rightTag M (read M f (M.ordered r y))

private theorem v_fromTriple {Γ : Type u} {A : Ctx M Γ} {y q r : Γ → M.obj}
    (f : M.obj) (a : V A y) (b : V A q) (c : V A r) :
    V A (fun z => fromTriple M f (y z) (q z) (r z)) :=
  V.ite (a.eq (V.const _)) ((V.const _).ord b)
    ((V.const _).ord ((V.const f).rd (c.ord a)))

private def PaintRule (n : N M) (κ f g j u z : M.obj) :=
  ∃ t, Pattern n κ t ∧ Fills n κ t u ∧
    ((¬ ThreeHoles n κ t) ∧ z = rightTag M (read M g t) ∨
    ∃ T y q r, ReadsThree n κ t u T ∧ Tags n κ t y ∧ app M.mem j T (M.ordered q r) ∧
      z = fromTriple M f y q r)

private theorem paint_unique {a b : M.obj} (hk : M.Ordinal κ)
    (hj : graph M.mem j (triple M.mem (quot M)) (product M.mem (quot M) (cantor M)))
    (h : PaintRule n κ f g j u a) (k : PaintRule n κ f g j u b) : a = b := by
  obtain ⟨_,p,r,h⟩ := h
  obtain ⟨_,p',r',k⟩ := k
  obtain rfl := pattern_unique hk p p' r r'
  rcases h with ⟨ne,rfl⟩|⟨_,_,_,_,d,y,app,rfl⟩ <;>
    rcases k with ⟨ne',rfl⟩|⟨_,_,_,_,d',y',app',rfl⟩
  · rfl
  · exact (ne (reads_holes d')).elim
  · exact (ne' (reads_holes d)).elim
  obtain rfl := reads_unique d d'
  obtain rfl := y.unique y'
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) ((read_spec hj app).symm.trans (read_spec hj app'))
  rfl

private theorem paint_exists (maps : Roster n κ f g)
    (hj : graph M.mem j (triple M.mem (quot M)) (product M.mem (quot M) (cantor M)))
    (h : InjTuple M n (sumSet M κ) u) :
    ∃ z, PaintRule n κ f g j u z ∧ M.mem z (sumSet M κ) := by
  obtain ⟨t,y,p,a,_,r⟩ := pattern_exists (κ:=κ) (fun _ hx => hx) h
  by_cases w : ThreeHoles n κ t
  · obtain ⟨T,d,ht⟩ := reads_exists r w
    obtain ⟨v,⟨⟨q,s,hq,hs,e⟩,ap⟩,_⟩ := hj.2 _ ht
    obtain rfl := (op_iff M q s v).mp e
    refine ⟨_,⟨t,p,r.2,.inr ⟨T,y,q,s,d,a,ap,rfl⟩⟩,?_⟩
    apply (mem_tagged _ _ _ _).mpr
    unfold fromTriple
    by_cases hy : y = M.empty
    · exact .inl ⟨q,hq,ite_eq_left hy⟩
    have low : Low n κ y := ⟨hy,t,p,a,w⟩
    obtain ⟨z,⟨hz,apz⟩,_⟩ := maps.1.2 (M.ordered s y) ⟨s,y,hs,low,rfl⟩
    rw [ite_eq_right hy,read_spec maps.1 apz]
    exact .inr ⟨z,hz,rfl⟩
  obtain ⟨z,⟨hz,apz⟩,_⟩ := maps.2.2 t ⟨p,w⟩
  refine ⟨_,⟨t,p,r.2,.inl ⟨w,rfl⟩⟩,?_⟩
  rw [read_spec maps.2 apz]
  exact (mem_tagged _ _ _ _).mpr (.inr ⟨z,hz,rfl⟩)

theorem paint (hk : M.Ordinal κ) (maps : Roster n κ f g)
    (hj : graph M.mem j (triple M.mem (quot M)) (product M.mem (quot M) (cantor M))) :
    ∃ W, graph M.mem W (InjTuple M n (sumSet M κ)) (fun z => M.mem z (sumSet M κ)) ∧
      (∀ t u, High n κ t → Respects n κ (quot M) t u →
        app M.mem W u (rightTag M (read M g t))) ∧
      (∀ t u T y q r, Pattern n κ t → Tags n κ t y → Respects n κ (quot M) t u →
        ReadsThree n κ t u T → app M.mem j T (M.ordered q r) →
        app M.mem W u (if y = M.empty then leftTag M q else
          rightTag M (read M f (M.ordered r y)))) := by
  obtain ⟨S,hS⟩ := inj_set M n (sumSet M κ)
  let F := fun u => pick M.empty (PaintRule n κ f g j u)
  have d : V (base M) F := by
    apply V.pick (r:=PaintRule n κ f g j) (V.const _)
    unfold PaintRule Pattern Slot graph ExistsUnique Fills ReadsThree FirstThree Tags
      ThreeHoles Hole leftTag rightTag
    simp only [app_iff,op_iff]
    repeat' first | with_reducible apply v_fromTriple | with_reducible apply v_rowValue | fo1
  have eval (u z) (a : PaintRule n κ f g j u z) : F u = z :=
    pick_spec a (fun _ b => paint_unique hk hj b a)
  have typed (u) (hu : M.mem u S) : M.mem (F u) (sumSet M κ) := by
    obtain ⟨z,hz,e⟩ := paint_exists maps hj ((hS _).mp hu)
    rwa [eval u z hz]
  obtain ⟨W,hW,w⟩ := graph_exists_on (M:=M) S (B:=fun z => M.mem z (sumSet M κ)) d typed
  have e : (fun u => M.mem u S) = InjTuple M n (sumSet M κ) := funext fun u => propext (hS u)
  rw [e] at hW
  have rule (u z) (hu : InjTuple M n (sumSet M κ) u) (h : PaintRule n κ f g j u z) :
      app M.mem W u z := eval u z h ▸ w u ((hS _).mpr hu)
  refine ⟨W,hW,?_,?_⟩
  · exact fun t u h r => rule u _ r.1 ⟨t,h.1,r.2,.inl ⟨h.2,rfl⟩⟩
  exact fun t u T y q r p a b c k => rule u _ b.1
    ⟨t,p,b.2,.inr ⟨T,y,q,r,c,a,k,rfl⟩⟩

end InvariantsUniversality.Chapter6.InternalJ
