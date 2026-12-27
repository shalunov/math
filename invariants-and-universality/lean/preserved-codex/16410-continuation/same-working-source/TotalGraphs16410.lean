import InternalSeparation16410
/-! Totalized graph evaluation, with a definable value even off the domain. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X : Type u} {D : M.Ctx X}
  {A B f x : M.obj}

def uniqueAt (M : ZFCModel.{u}) (f x y : M.obj) : Prop :=
  M.atPair f x y ∧ ∀ z, M.atPair f x z → z=y

def ev (M : ZFCModel.{u}) (f x : M.obj) : M.obj := by
  classical
  exact if h : ∃ y, M.uniqueAt f x y then Classical.choose h else M.empty

theorem ev_map (h : M.Map f A B) (u : M.mem x A) : M.ev f x = M.app f x := by
  have e : ∃ y, M.uniqueAt f x y :=
    ⟨_,(h.2 _ u).2,fun _ v => (map_at h v).symm⟩
  unfold ev
  rw [dite_eq_left e]
  exact (map_at h (Classical.choose_spec e).1).symm

theorem ev_mem (h : M.Map f A B) (u : M.mem x A) : M.mem (M.ev f x) B := by
  rw [ev_map h u]; exact (h.2 _ u).1

theorem ev_inj (h : M.Map f A B) (j : M.InjOn f A) {y : M.obj}
    (u : M.mem x A) (v : M.mem y A) (e : M.ev f x=M.ev f y) : x=y :=
  j _ _ u v ((ev_map h u).symm.trans (e.trans (ev_map h v)))

theorem DF.ev {g l : X → M.obj} (a : DF D g) (b : DF D l) :
    DF D (fun s => M.ev (g s) (l s)) := by
  apply DF.graph
  have t : DP (bindC D) (fun y => M.uniqueAt (g y.1) (l y.1) y.2 ∨
      (¬(∃ z, M.uniqueAt (g y.1) (l y.1) z)) ∧ y.2 = M.empty) := by
    have a1 := a.up
    have a2 := a.up.up
    have a3 := a.up.up.up
    have b1 := b.up
    have b2 := b.up.up
    have b3 := b.up.up.up
    unfold uniqueAt
    df16410
  apply t.congr
  intro y
  let p := g y.1
  let q := l y.1
  change M.uniqueAt p q y.2 ∨ (¬(∃ z, M.uniqueAt p q z)) ∧ y.2 = M.empty ↔
    y.2=M.ev p q
  unfold ZFCModel.ev
  split
  · rename_i h
    exact ⟨fun w => w.elim (fun u => (Classical.choose_spec h).2 _ u.1)
      (fun x => (x.1 h).elim), fun e => .inl (e.symm ▸ Classical.choose_spec h)⟩
  · rename_i h
    exact ⟨fun w => w.elim (fun u => (h ⟨_,u⟩).elim) And.right,fun e => .inr ⟨h,e⟩⟩

theorem DP.sub {f g : X → M.obj} (a : DF D f) (b : DF D g) :
    DP D (fun x => M.sub (f x) (g x)) :=
  DP.every (R := fun x y => M.mem y (f x) → M.mem y (g x))
    ((DP.mem (DF.here _) a.up).imp (DP.mem (DF.here _) b.up))

theorem DP.inj {f g : X → M.obj} (a : DF D f) (b : DF D g) :
    DP D (fun x => ∀ i j, M.mem i (g x) → M.mem j (g x) →
      M.ev (f x) i = M.ev (f x) j → i=j) := by
  have a2 := a.up.up
  have b2 := b.up.up
  apply DP.every
  apply DP.every
  apply DP.imp
  · exact DP.mem (DF.here _).up b2
  apply DP.imp
  · exact DP.mem (DF.here _) b2
  exact (DP.eq (a2.ev (DF.here _).up) (a2.ev (DF.here _))).imp (DP.eq (DF.here _).up (DF.here _))

theorem func (M : ZFCModel.{u}) (A B : M.obj) (F : M.obj → M.obj)
    (d : DF (singleC M) F) (h : ∀ x, M.mem x A → M.mem (F x) B) :
    ∃ f, M.Map f A B ∧ ∀ x, M.mem x A → M.ev f x = F x := by
  obtain ⟨l,r⟩ := d
  have form : DP (bindC (bindC (singleC M))) (fun z => z.2=F z.1.2) := by
    refine ⟨l,fun k j => ?_⟩
    obtain ⟨p,v⟩ := r k (fun _ => j 1) (j 0)
    refine ⟨p,fun z s e => (v z.1.2 s ⟨e.1,fun _ => e.2 1⟩).trans ?_⟩
    exact (congrArg (fun t => t=F z.1.2) (e.2 0)).to_iff
  obtain ⟨f,k⟩ := M.defineRel A B (fun x y => y=F x) form
  obtain ⟨m,q⟩ := k.map fun x u => ⟨_,h _ u,rfl,fun _ _ t => t⟩
  exact ⟨_,m,fun x u => (ev_map m u).trans (q x u)⟩

theorem gap_image {k : M.obj} (small : ¬M.AtMost k A) (F : M.obj → M.obj)
    (d : DF (singleC M) F) : ∃ y, M.mem y k ∧ ∀ x, M.mem x A → F x ≠ y := by
  obtain ⟨l,r⟩ := d
  have form : DP (bindC (bindC (singleC M))) (fun z => z.1.2=F z.2) := by
    refine ⟨l,fun k j => ?_⟩
    obtain ⟨p,v⟩ := r k (fun _ => j 0) (j 1)
    exact ⟨p,fun z s e => (v z.2 s ⟨e.1,fun _ => e.2 0⟩).trans
       (congrArg (fun t => t=F z.2) (e.2 1)).to_iff⟩
  obtain ⟨_,h⟩ := M.defineRel k A (fun y x => y=F x) form
  apply Classical.byContradiction
  intro n
  apply small
  apply disjoint_codes h
  · intro y u
    exact Classical.byContradiction fun e => n ⟨y,u,fun x p t => e ⟨x,p,t.symm⟩⟩
  · exact fun _ _ _ _ _ _ p q => p.trans q.symm

end IU16410.ZFCModel
