import ICStatement

open FirstOrder FirstOrder.Language
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {α : Type}

/-- Pure membership formulas with parameters, in a variable context α. -/
def D (P : (α → V) → Prop) : Prop :=
  ∃ (n : ℕ) (a : Fin n → V) (φ : L.Formula (α ⊕ Fin n)),
    ∀ v, P v ↔ φ.Realize (Sum.elim v a)

def D₁ (P : V → Prop) := D (fun v : Bool → V => P (v true))
def D₂ (P : V → V → Prop) := D (fun v : Bool → V => P (v true) (v false))

inductive Coord : ((α → V) → V) → Prop where
  | arg (i : α) : Coord (fun v => v i)
  | par (a : V) : Coord (fun _ => a)

omit S in
theorem Coord.slot {x : (α → V) → V} (h : Coord x) (j : Fin 2) :
    ∃ i : α ⊕ Fin 2, ∃ a : Option V, ∀ (v : α → V) (p : Fin 2 → V),
      (∀ b, a = some b → p j = b) → x v = Sum.elim v p i := by
  cases h with
  | arg i => exact ⟨.inl i, none, fun _ _ _ => rfl⟩
  | par b => exact ⟨.inr j, some b, fun _ _ H => (H b rfl).symm⟩

omit S in
theorem Coord.pair {x y : (α → V) → V} (hx : Coord x) (hy : Coord y)
    (v₀ : V) :
    ∃ (p : Fin 2 → V) (i j : α ⊕ Fin 2),
      ∀ v, x v = Sum.elim v p i ∧ y v = Sum.elim v p j := by
  obtain ⟨i, a, ha⟩ := hx.slot 0
  obtain ⟨j, b, hb⟩ := hy.slot 1
  refine ⟨![a.getD v₀,b.getD v₀], i, j, fun v => ⟨ha v _ ?_,hb v _ ?_⟩⟩
  · intro c eq; rw [eq]; rfl
  · intro c eq; rw [eq]; rfl

theorem D.mem [Nonempty V] {x y : (α → V) → V}
    (hx : Coord x) (hy : Coord y) : D (fun v => e (x v) (y v)) := by
  obtain ⟨p,i,j,h⟩ := hx.pair hy (Classical.arbitrary V)
  refine ⟨2,p,Relations.formula₂ (L := L) ⟨rfl⟩ (.var i) (.var j),fun v => ?_⟩
  dsimp only
  rw [(h v).1,(h v).2]
  exact (Formula.realize_rel₂ (L := L) (R := ⟨rfl⟩) (v := Sum.elim v p) (t₁ := .var i) (t₂ := .var j)).symm

theorem D.eq [Nonempty V] {x y : (α → V) → V}
    (hx : Coord x) (hy : Coord y) : D (fun v => x v = y v) := by
  obtain ⟨p,i,j,h⟩ := hx.pair hy (Classical.arbitrary V)
  refine ⟨2,p,Term.equal (.var i) (.var j),fun v => ?_⟩
  dsimp only
  rw [(h v).1,(h v).2,Formula.realize_equal]
  rfl

variable {P Q : (α → V) → Prop}

theorem D.not (h : D P) : D (fun v => ¬ P v) := by
  obtain ⟨n,a,φ,hφ⟩ := h
  exact ⟨n,a,φ.not,fun v => (not_congr (hφ v)).trans Formula.realize_not.symm⟩

theorem D.and (h : D P) (g : D Q) : D (fun v => P v ∧ Q v) := by
  obtain ⟨n,a,φ,hφ⟩ := h
  obtain ⟨m,b,ψ,hψ⟩ := g
  let l : α ⊕ Fin n → α ⊕ Fin (n+m) := Sum.map id (Fin.castAdd m)
  let r : α ⊕ Fin m → α ⊕ Fin (n+m) := Sum.map id (Fin.natAdd n)
  refine ⟨n+m,Fin.append a b,φ.relabel l ⊓ ψ.relabel r,fun v => ?_⟩
  have hl : (Sum.elim v (Fin.append a b)) ∘ l = Sum.elim v a := by
    funext i; cases i <;> simp [l,Fin.append_left]
  have hr : (Sum.elim v (Fin.append a b)) ∘ r = Sum.elim v b := by
    funext i; cases i <;> simp [r,Fin.append_right]
  dsimp only
  rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel,hl,hr,hφ,hψ]

theorem D.congr (h : D P) (f : ∀ v, P v ↔ Q v) : D Q :=
  (show P = Q from funext fun v => propext (f v)) ▸ h

theorem D.or (h : D P) (g : D Q) : D (fun v => P v ∨ Q v) :=
  (h.not.and g.not).not.congr fun _ => by tauto

theorem D.imp (h : D P) (g : D Q) : D (fun v => P v → Q v) :=
  (h.and g.not).not.congr fun _ => by tauto

theorem D.iff (h : D P) (g : D Q) : D (fun v => P v ↔ Q v) :=
  ((h.imp g).and (g.imp h)).congr fun _ => iff_iff_implies_and_implies.symm

theorem D.ex {R : (α → V) → V → Prop}
    (h : D (fun v : α ⊕ Unit → V => R (fun i => v (.inl i)) (v (.inr ())))) :
    D (fun v => ∃ x, R v x) := by
  obtain ⟨n,a,φ,hφ⟩ := h
  let m : (α ⊕ Unit) ⊕ Fin n → (α ⊕ Fin n) ⊕ Unit :=
    Sum.elim (Sum.elim (fun i => .inl (.inl i)) Sum.inr) (fun j => .inl (.inr j))
  refine ⟨n,a,(φ.relabel m).iExs Unit,fun v => ?_⟩
  rw [Formula.realize_iExs]
  have aux (f : Unit → V) :
      R v (f ()) ↔ (φ.relabel m).Realize (Sum.elim (Sum.elim v a) f) := by
    have eq : Sum.elim (Sum.elim v a) f ∘ m = Sum.elim (Sum.elim v f) a := by
      funext i; rcases i with (i|i)|i <;> rfl
    rw [Formula.realize_relabel,eq]
    exact hφ (Sum.elim v f)
  exact ⟨fun ⟨x,hx⟩ => ⟨fun _ => x,(aux _).mp hx⟩,
    fun ⟨f,hf⟩ => ⟨f (),(aux f).mpr hf⟩⟩

theorem D.all {R : (α → V) → V → Prop}
    (h : D (fun v : α ⊕ Unit → V => R (fun i => v (.inl i)) (v (.inr ())))) :
    D (fun v => ∀ x, R v x) :=
  (D.ex (R := fun v x => ¬R v x) h.not).not.congr fun _ => by simp

theorem D₂.code {p : V → V → Prop} (h : D₂ p) :
    ∃ (n : ℕ) (a : Fin n → V) (φ : L.Formula (Fin (n+2))),
      ∀ x y, p x y ↔ φ.Realize (Fin.cons x (Fin.cons y a)) := by
  obtain ⟨n,a,φ,hφ⟩ := h
  let m : Bool ⊕ Fin n → Fin (n+2) :=
    Sum.elim (fun b => if b then 0 else Fin.succ 0) (fun i => i.succ.succ)
  refine ⟨n,a,φ.relabel m,fun x y => ?_⟩
  let v : Bool → V := fun b => if b then x else y
  have eq : (Fin.cons x (Fin.cons y a) : Fin (n+2) → V) ∘ m = Sum.elim v a := by
    funext i
    rcases i with (_|_)|i <;> simp [m,v]
  rw [Formula.realize_relabel,eq]
  exact hφ v

theorem ZF.sep {z w : V} (h : ZF z w) (a : V) (P : V → Prop) (d : D₁ P) :
    ∃ b, ∀ x, e x b ↔ e x a ∧ P x := by
  obtain ⟨n,p,φ,r⟩ := D₂.code (p := fun x _ => P x) d
  obtain ⟨b,hb⟩ := (h.2.2.2.2.2.2.2.2 n φ p a).1
  exact ⟨b,fun x => (hb x).trans (and_congr_right fun _ => (r x x).symm)⟩

theorem ZF.repl {z w : V} (h : ZF z w) (a : V) (P : V → V → Prop) (d : D₂ P)
    (f : ∀ x, e x a → ∃! y, P x y) : ∃ b, ∀ y, e y b ↔ ∃ x, e x a ∧ P x y := by
  obtain ⟨n,p,φ,r⟩ := d.code
  obtain ⟨b,hb⟩ := (h.2.2.2.2.2.2.2.2 n φ p a).2 (by simpa only [← r] using f)
  exact ⟨b, fun y => by simpa only [← r] using hb y⟩

theorem ZF.induct {z w : V} (h : ZF z w) (P : V → Prop) (d : D₁ P)
    (zero : P z) (step : ∀ i j, N w i → succ i j → P i → P j) :
    ∀ i, N w i → P i := by
  obtain ⟨b,hb⟩ := h.sep w P d
  have ib : ind z b := by
    refine ⟨(hb _).mpr ⟨h.2.1.1,zero⟩,?_⟩
    intro i hi
    obtain ⟨ni,pi⟩ := (hb i).mp hi
    obtain ⟨j,nj,sij⟩ := h.2.1.2 i ni
    exact ⟨j,(hb _).mpr ⟨nj,step _ _ ni sij pi⟩,sij⟩
  exact fun i hi => ((hb i).mp (h.2.2.1 b ib i hi)).2

end IU842
