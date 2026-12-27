import IU863Derivatives
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Chart
variable {P : M.obj} {C E t a : Real M} {s r n m : N M}

def node (t : Real M) (s : N M) := col t (lo s)

theorem nodeD (t : Real M) (h : Num A i) : RV A (fun v => node t (i v)) :=
  colD (RV.const _) h.lo

/-- The next index in the model roster keeps the old prefix in the
refined topology and witnesses disagreement with roster entry n. -/
def Advance (C E t : Real M) (P : M.obj) (n s r : N M) :=
  M.mem (node t r).v P ∧ hi s ≤ hi r ∧ n < hi r ∧
  Near C E (node t s) (node t r) (hi s) ∧ ¬ Agree (node t r) (col t n) (hi r)

theorem advanceD (C E t : Real M) (P : M.obj) (h : Num A i)
    (u : Num A j) (v : Num A k) :
    D A (fun z => Advance C E t P (i z) (j z) (k z)) :=
  ((nodeD t v).v.mem (V.const _)).and ((u.hi.le v.hi).and ((h.lt v.hi).and
    ((nearD _ _ (nodeD t u) (nodeD t v) u.hi).and
      (agreeD (nodeD t v) (colD (RV.const t) h) v.hi).neg)))

def advance (C E t : Real M) (P : M.obj) (n s : N M) :=
  minim (Advance C E t P n s)

theorem stepAdvance (C E t : Real M) (P : M.obj) : Step (advance C E t P) :=
  by
    intro Γ A i j u v
    exact minD (P:=fun a => Advance C E t P (i a) (j a))
      (advanceD C E t P u.up v.up (Num.norm (V.last _)))

structure Roster (C E t : Real M) (P : M.obj) : Prop where
  dense : ∀ a : Real M, M.mem a.v P → Crowded C E P a
  covers : ∀ a : Real M, M.mem a.v P → ∃ i, col t i = a

theorem Roster.advance_ok (h : Roster C E t P) (n s : N M) (v : M.mem (node t s).v P) :
    Advance C E t P n s (advance C E t P n s) := by
  apply (min_spec (P:=Advance C E t P n s)
    (fun u => advanceD _ _ _ _ (Num.const _) (Num.const _) u) ?_).1
  have e : ∃ b : Real M, M.mem b.v P ∧ Near C E (node t s) b (hi s) ∧ b ≠ col t n := by
    by_cases q : node t s = col t n
    · obtain ⟨b,u,d,g⟩ := h.dense _ v (hi s)
      exact ⟨b,u,g,fun l => d (congrArg Real.v (l.trans q.symm))⟩
    exact ⟨_,v,fun _ _ => rfl,q⟩
  obtain ⟨b,y,w,z⟩ := e
  obtain ⟨j,l⟩ := h.covers b y
  obtain ⟨d,u⟩ := not_forall.mp (mt Real.by_bit z)
  refine ⟨cp j (S (plus (hi s) (plus n d))),?_⟩
  unfold Advance node at *
  simp only [lo_cp,hi_cp,l]
  refine ⟨y,ll (leP _ _) (.inr (next _)),ltS.mpr (ll (leP _ _) (leQ _ _)),w,?_⟩
  exact fun p => u (p _ (ltS.mpr (ll (leQ _ _) (leQ _ _))))

variable {w : Fn M}
structure Run (C E t : Real M) (P : M.obj) (w : Fn M) : Prop where
  internal : Inside w
  member : ∀ i, M.mem (node t (w i)).v P
  step : ∀ i, Advance C E t P i (w i) (w (S i))

theorem Roster.run (h : Roster C E t P) (v : M.mem a.v P) :
    ∃ w, Run C E t P w := by
  obtain ⟨j,b⟩ := h.covers _ v
  let w := iter (cp j 0) (advance C E t P)
  have l : Inside w := graph_exists (Num.iter (s:=fun _ => advance C E t P)
    (Num.const _) (Num.norm (V.root M))
    (stepAdvance C E t P (Num.norm (V.last _)).up (Num.norm (V.last _))))
  have z (i) : w (S i) = advance C E t P i (w i) := iter_succ _ (stepAdvance _ _ _ _) _
  have m (i) : M.mem (node t (w i)).v P := by
    apply D.ind (r:=fun j => M.mem (node t (w j)).v P) _ _ _ i
    · exact (nodeD t ((FnV.fixed l).call (Num.norm (V.root _)))).v.mem (V.const _)
    · unfold w node; rw [iter_zero _ (stepAdvance _ _ _ _),lo_cp,b]; exact v
    intro j q
    rw [z]
    exact (h.advance_ok _ _ q).1
  exact ⟨w,l,m,fun i => by rw [z]; exact h.advance_ok _ _ (m _)⟩

theorem Run.keeps (h : Run C E t P w) (l : n ≤ m) :
    hi (w n) ≤ hi (w m) ∧ Near C E (node t (w n)) (node t (w m)) (hi (w n)) := by
  revert l
  apply D.ind (r:=fun j => n ≤ j → hi (w n) ≤ hi (w j) ∧
    Near C E (node t (w n)) (node t (w j)) (hi (w n))) _ _ _ m
  · let j := Num.norm (V.root M)
    let u := (FnV.fixed h.internal).call j
    exact ((Num.const _).le j).imp (((Num.const _).le u.hi).and
      (nearD _ _ (RV.const _) (nodeD _ u) (Num.const _)))
  · rintro (rfl|p)
    · exact ⟨refl _,fun _ _ => rfl⟩
    exact (lt0 _ p).elim
  intro j ih v
  rcases v with rfl|e
  · exact ⟨refl _,fun _ _ => rfl⟩
  obtain ⟨p,k⟩ := ih (ltS.mp e)
  obtain ⟨_,q,_,d,_⟩ := h.step j
  exact ⟨ll p q,k.trans (d.mono p)⟩

theorem Run.escapes (h : Run C E t P w) :
    ∃ b : Real M, Cluster C E (fun x => M.mem x.v P) b ∧ ∀ i, col t i ≠ b := by
  let L := fun i => key C E (node t (w (S i))) i
  let f := fun i => bit (node t (w (S i))) i
  let i := Num.norm (V.root M)
  let r := nodeD t ((FnV.fixed h.internal).call i.s)
  have u : Inside L := graph_exists (keyD (RV.const _) (RV.const _) r i)
  have g : Inside f := graph_exists (bitD r i)
  have b (j) : bit (tape f) j = bit (node t (w (S j))) j := by
    rw [g.bit_tape]; exact bit_bool _ _
  have v (j) : j < hi (w (S j)) := (h.step j).2.2.1
  have k (j) : Agree (tape f) (node t (w j)) (hi (w j)) := by
    intro k l
    rw [b]
    rcases total (S k) j with p|p
    · exact (h.keeps p).2.agree k (v k)
    exact ((h.keeps (.inr p)).2.agree k l).symm
  refine ⟨tape f,⟨L,u,fun j => ⟨_,h.member j,fun l p => ?_,fun l p => ?_⟩⟩,fun j e => ?_⟩
  · exact ((h.keeps (Sle.mpr p)).2 l (v _)).symm
  · exact k j l (tll (v _) (h.keeps (Sle.mpr p)).1)
  apply (h.step j).2.2.2.2
  rw [e]
  exact fun _ p => (k _ _ p).symm

theorem isolated {G : M.obj} {i : N M} {r : Real M}
    (d : Borel G C) (v : M.mem a.v P)
    (sub : ∀ x : Real M, M.mem x.v P → Inverse G E r i x)
    (cover : ∀ x, Inverse G E r i x → ∃ j, col t j = x) :
    ¬ ∀ x, M.mem x P → Crowded C E P (view M x) := by
  intro q
  have h : Roster C E t P :=
    ⟨fun x u => by simpa only [view_eq] using q x.v u,fun x u => cover _ (sub x u)⟩
  obtain ⟨w,p⟩ := h.run v
  obtain ⟨b,l,e⟩ := p.escapes
  obtain ⟨j,t⟩ := cover b (l.inverse d sub)
  exact e j t
end Chart

end IU863.Labels
end
