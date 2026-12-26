import J821Sum
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

variable {P Q T : N M → Prop} {m n : N M} {f g : Fn M}
theorem child {w b : N M} (h : Level n w) (d : b = 0 ∨ b = 1) :
    Level (S n) (extend w b) := by
  obtain ⟨x,rfl⟩ := h
  let p := fun i => if i < n then bit x i else b
  have hp : Inside p := by apply graph_exists; unfold p; jl
  have a : Agree (tape p) x n := by
    intro i l; rw [hp.bit_tape]; simp [p,l]
  refine ⟨tape p,?_⟩
  rw [cyl_extend,cyl_eq a,hp.bit_tape]
  simp only [p,ite_eq_right (ir n)]
  rcases d with rfl|rfl <;> simp

theorem parent {v : N M} (h : Level (S n) v) :
    ∃ w, Level n w ∧ (extend w 0 = v ∨ extend w 1 = v) := by
  obtain ⟨x,rfl⟩ := h
  refine ⟨Cyl x n,⟨x,rfl⟩,?_⟩
  rw [cyl_extend,bit]
  split <;> simp

theorem extend_inj {u v b d : N M} (h : Level n u) (k : Level n v)
    (e : extend u b = extend v d) : u = v ∧ b = d := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨c,rfl⟩ := k
  have p := cp_inj (cp_inj e).2
  simp only [Cyl,tab,hi_cp] at p
  exact ⟨congrArg (cp n) p.2,p.1⟩

theorem twice (a : Card P m) (b : Inside f) (c : Inside g)
    (fi : ∀ i j, P i → P j → f i = f j → i = j)
    (gi : ∀ i j, P i → P j → g i = g j → i = j)
    (dis : ∀ i j, P i → P j → f i ≠ g j)
    (e : ∀ x, Q x ↔ ∃ i, P i ∧ (f i = x ∨ g i = x)) : Card Q (plus m m) := by
  let I := fun x => ∃ i, P i ∧ f i = x
  let J := fun x => ∃ i, P i ∧ g i = x
  have i : Card I m := a.map b fi fun _ => Iff.rfl
  have j : Card J m := a.map c gi fun _ => Iff.rfl
  apply i.add j
  · rintro _ ⟨u,h,rfl⟩ ⟨v,k,l⟩
    exact dis u v h k l.symm
  intro x; rw [e]
  constructor
  · rintro ⟨u,h,l|l⟩
    · exact .inl ⟨u,h,l⟩
    · exact .inr ⟨u,h,l⟩
  · rintro (⟨u,h,l⟩|⟨u,h,l⟩)
    · exact ⟨u,h,.inl l⟩
    · exact ⟨u,h,.inr l⟩

theorem level_count (n : N M) : Card (Level n) (pow n) := by
  apply D.ind (r:=fun n => Card (Level n) (pow n)) _ _ _ n
  · let b := Num.norm (V.root M)
    exact cardD (P:=fun a => Level (asN M a)) (levelD b.up (Num.norm (V.last _)))
      (stretchD (Num.const _) b)
  · rw [pow,stretch_zero]; exact Card.one level_zero
  · intro i h
    rw [pow,stretch_s]
    have t (b : N M) : Inside (fun w => extend w b) := by
      apply graph_exists; unfold extend; fd
    refine twice h (t 0) (t 1) (fun _ _ u v e => (extend_inj u v e).1)
      (fun _ _ u v e => (extend_inj u v e).1)
      (fun _ _ u v e => nz (extend_inj u v e).2.symm) (fun x => ⟨parent,?_⟩)
    rintro ⟨u,e,rfl|rfl⟩
    · exact child e (.inl rfl)
    · exact child e (.inr rfl)

def growPair (b u : N M) := cp (lo u) (extend (hi u) b)

theorem Dcopies {P : Γ → N M → Prop} (a : Family A P) (b : Num A i)
    (c : Num A j) : D A (fun t => Copies (P t) (i t) (j t)) := by
  apply D.exN; apply D.exN
  let r := Num.norm (V.last A)
  let s := Num.norm (V.last A.up)
  exact (c.up.up.eq (r.up.cp s)).and
    ((a.up.up.test r.up).and (levelD b.up.up s))

theorem growPair_inj {u v b d : N M} (h : Copies P n u) (k : Copies P n v)
    (e : growPair b u = growPair d v) : u = v ∧ b = d := by
  obtain ⟨a,x,rfl,_,l⟩ := h
  obtain ⟨c,y,rfl,_,r⟩ := k
  simp only [growPair,lo_cp,hi_cp] at e
  obtain ⟨rfl,t⟩ := cp_inj e
  obtain ⟨rfl,rfl⟩ := extend_inj l r t
  exact ⟨rfl,rfl⟩

theorem copy_count (d : LocalPred M P) (a : Card P m) (n : N M) :
    Card (Copies P n) (stretch m n) := by
  apply D.ind (r:=fun n => Card (Copies P n) (stretch m n)) _ _ _ n
  · let b := Num.norm (V.root M)
    let j := Num.norm (V.last (base M))
    exact cardD (P:=fun t => Copies P (asN M t))
      (Dcopies (P:=fun _ => P) (d (Num.norm (V.last _))) b.up j)
      (stretchD (Num.const _) b)
  · rw [stretch_zero]
    apply a.map (f:=fun w => cp w (cp 0 0)) (graph_exists (by fd))
      (fun _ _ _ _ e => (cp_inj e).1)
    intro x
    constructor
    · rintro ⟨w,v,rfl,h,l⟩
      rw [(level_zero _).mp l]
      exact ⟨w,h,rfl⟩
    · rintro ⟨w,h,rfl⟩
      exact ⟨_,_,rfl,h,(level_zero _).mpr rfl⟩
  · intro i h
    rw [stretch_s]
    have t (b : N M) : Inside (growPair b) := by
      apply graph_exists; unfold growPair extend; fd
    refine twice h (t 0) (t 1) (fun _ _ u v e => (growPair_inj u v e).1)
      (fun _ _ u v e => (growPair_inj u v e).1)
      (fun _ _ u v e => nz (growPair_inj u v e).2.symm) (fun x => ?_)
    constructor
    · rintro ⟨w,v,rfl,p,u⟩
      obtain ⟨r,q,e⟩ := parent u
      refine ⟨cp w r,⟨_,_,rfl,p,q⟩,?_⟩
      simp only [growPair,lo_cp,hi_cp]
      exact e.imp (congrArg (cp w)) (congrArg (cp w))
    · rintro ⟨_,⟨w,v,rfl,p,u⟩,e⟩
      simp only [growPair,lo_cp,hi_cp] at e
      rcases e with rfl|rfl
      · exact ⟨_,_,rfl,p,child u (.inl rfl)⟩
      · exact ⟨_,_,rfl,p,child u (.inr rfl)⟩

end IU821FO

