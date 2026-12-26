import IU222Size
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

variable {I F B C : M.obj}

theorem finite_countable (h : FiniteIn M B) : CountableIn M B := by
  obtain ⟨e,k,q⟩ := size_bijection (card_spec h)
  let R := fun x z => ∃ j : N M, j < card M B ∧ read M e j.v = x ∧ z = j.v
  let v := fun x => pick M.empty (R x)
  have d : V (base M) v := by
    apply V.pick (r:=R) (V.const _)
    unfold R; fb222
  have z (x) (hx : M.mem x B) :
      ∃ j : N M, read M (array M B v) x = j.v ∧ read M e j.v = x := by
    obtain ⟨i,hi,rfl⟩ := (k _).mp hx
    refine ⟨i,(array_read (array_spec d) hx).trans ?_,rfl⟩
    apply pick_spec (p:=R _) ⟨i,hi,rfl,rfl⟩
    rintro _ ⟨j,hj,eq,rfl⟩
    rw [q j i hj hi eq]
  refine ⟨array M B v,?_,?_⟩
  · intro x hx
    obtain ⟨j,p,_⟩ := z _ hx
    rw [p]; exact j.ok
  · intro x y hx hy a
    obtain ⟨i,p,u⟩ := z _ hx
    obtain ⟨j,r,v⟩ := z _ hy
    obtain rfl := N.ext (p.symm.trans (a.trans r))
    exact u.symm.trans v

theorem same_size_sub (b : FiniteIn M B) (c : FiniteIn M C)
    (e : card M B = card M C) (p : M.sub B C) : B = C := by
  have hb := card_spec b
  have hc := card_spec c
  rw [e] at hb
  obtain ⟨t,g⟩ := hc.1
  apply M.ext
  intro x
  refine ⟨p x,fun hx => ?_⟩
  obtain ⟨i,hi,rfl⟩ := (g _).mp hx
  generalize card M C = n at hb g hi
  rcases casesN n with rfl|⟨m,rfl⟩
  · exact (lt0 _ hi).elim
  obtain ⟨u,w⟩ := hb.1
  have hu := (w _).mpr ⟨0,ltS.mpr (zle _),rfl⟩
  apply byContradiction
  intro ni
  let idx := fun j => if j=i then m else j
  let choose := fun j => read M t (idx j).v
  let f := fun j => if M.mem (choose j) B then choose j else read M u (0 : N M).v
  obtain ⟨z,hz⟩ := seq_exists M (f:=f) (by unfold f choose idx; fu)
  apply hb.2 m (next m)
  refine ⟨z,fun y => ⟨?_,?_⟩⟩
  · intro hy
    obtain ⟨j,hj,rfl⟩ := (g _).mp (p _ hy)
    have ne : j ≠ i := fun e => ni (e ▸ hy)
    have hit : ∃ k, k < m ∧ idx k = j := by
      rcases ltS.mp hj with rfl|l
      · exact ⟨i,(ltS.mp hi).resolve_left (Ne.symm ne),ite_eq_left rfl⟩
      · exact ⟨j,l,ite_eq_right ne⟩
    obtain ⟨k,hk,h⟩ := hit
    exact ⟨k,hk,by rw [hz]; unfold f choose; rw [h,ite_eq_left hy]⟩
  · rintro ⟨j,_,rfl⟩
    rw [hz]
    unfold f
    split
    next h => exact h
    next => exact hu

/-- Uniform size of any internal, flip-invariant finite output on one
    product. This includes the intersection of that output with a fixed set. -/
theorem stable_count (m : FairFacts M) (c : CountableIn M I)
    (B : M.obj → M.obj) (d : V (base M) B)
    (inv : ∀ r t, Rows M I r → Rows M I t → FlipPair M I r t → B r = B t) :
    ∃ n, Typical M I (fun t => card M (B t) = n) := by
  apply byContradiction
  intro h
  let P := fun x r => card M (B r) ≠ asN M x
  have dp : D (base M).up (fun t => P t.1 t.2) := by
    have v : V (base M).up (fun t => B t.2) := by
      apply V.pull (B:=(base M).up) (r:=fun t => t.2) d
      intro e he
      rcases he with rfl|⟨z,rfl⟩
      · exact .inl rfl
      · exact Ctx.param _ _
    exact D.notEq ((d_card v).eq (Num.norm (V.root _).up))
  have e := m.simultaneous c (countable_omega M) P dp (fun x _ => by
    have z := m.zero_one c (fun t => card M (B t) = asN M x)
      ((d_card d).eq (Num.const _)) (fun r t u v f => by rw [inv _ _ u v f])
    exact (z.resolve_left (fun y => h ⟨_,y⟩)).subset (fun _ _ q => byContradiction q))
  obtain ⟨t,_,z⟩ := realize m c e
  exact z _ (card M (B t)).ok (asN_v _).symm

def cap (M : Model.{u}) (B C : M.obj) :=
  pick M.empty (fun W => ∀ d, M.mem d W ↔ M.mem d B ∧ M.mem d C)

theorem cap_spec (M : Model.{u}) (B C d : M.obj) :
    M.mem d (cap M B C) ↔ M.mem d B ∧ M.mem d C := by
  obtain ⟨w,h⟩ := sep B (p:=fun x => M.mem x C) (by fo)
  rw [cap,pick_spec h (fun _ e => M.ext _ _ fun z => (e z).trans (h z).symm)]
  exact h d

theorem d_cap {b c : Γ → M.obj} (u : V A b) (v : V A c) :
    V A (fun t => cap M (b t) (c t)) := by
  apply V.pick (r:=fun t w => ∀ d, M.mem d w ↔ M.mem d (b t) ∧ M.mem d (c t)) (V.const _)
  fo

theorem finite_conditional (m : FairFacts M) (c : CountableIn M I)
    (B : M.obj → M.obj) (d : V (base M) B) (fin : ∀ r, FiniteIn M (B r))
    (inv : ∀ r t, Rows M I r → Rows M I t → FlipPair M I r t → B r = B t)
    (h : ∀ x, M.mem x C → Typical M I (fun r => M.mem x (B r))) :
    FiniteIn M C ∧ Typical M I (fun r => M.sub C (B r)) := by
  have df (r) := fin_sub (G:=cap M (B r) C) (fin r) (fun _ u => ((cap_spec _ _ _ _).mp u).1)
  obtain ⟨n,k⟩ := stable_count m c _ (d_cap d (V.const C))
    (fun r t a b e => by rw [inv _ _ a b e])
  obtain ⟨r,_,hr⟩ := realize m c k
  have inc : Typical M I (fun t => M.sub (cap M (B r) C) (B t)) := by
    apply m.simultaneous c (finite_countable (df r)) (fun x t => M.mem x (B t))
    · apply V.mem (V.root M).up
      apply V.pull (B:=(base M).up) (r:=fun t => t.2) d
      intro v hv
      rcases hv with rfl|⟨z,rfl⟩
      · exact .inl rfl
      · exact Ctx.param _ _
    · exact fun x hx => h x ((cap_spec _ _ _ _).mp hx).2
  have sub : M.sub C (cap M (B r) C) := by
    intro x hx
    obtain ⟨s,_,⟨hs,u⟩,v⟩ := realize m c (typical_pair (typical_pair k inc) (h x hx))
    have z := same_size_sub (df r) (df s) (hr.trans hs.symm)
      (fun y hy => (cap_spec _ _ _ _).mpr ⟨u y hy,((cap_spec _ _ _ _).mp hy).2⟩)
    rw [z]
    exact (cap_spec _ _ _ _).mpr ⟨v,hx⟩
  exact ⟨fin_sub (df r) sub,inc.imp (fun _ _ w x hx => w x (sub x hx))⟩
end IU222FO
