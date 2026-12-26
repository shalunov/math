import IU862NativeAbsorption

/-! Countable-range transport for the reverse-product argument of §8.6.2. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

def PointFree (M : Model.{u}) (U : M.obj) :=
  ∀ x, Big M U (fun y => y ≠ x)

theorem pointFree_iff_no_singleton {X U : M.obj} (u : Ultra M X U) :
    PointFree M U ↔ ∀ x, ¬ M.mem (M.pair x x) U := by
  constructor
  · intro h x h₁
    obtain ⟨B,hB,disj⟩ := h x
    have b : M.sub M.empty X := fun z hz => (M.empty_spec z hz).elim
    apply u.bot (u.2.2.2.1 _ _ _ h₁ hB b ?_)
    intro y hy hyB
    have e := ((M.pair_spec x x y).mp hy).elim id id
    exact (disj y hyB e).elim
  · intro h x
    by_cases hx : M.mem x X
    · have a : M.sub (M.pair x x) X := fun y hy => by
        have e := ((M.pair_spec x x y).mp hy).elim id id
        rwa [e]
      rcases u.2.2.2.2 _ a with k|⟨B,hB,b⟩
      · exact (h x k).elim
      · exact ⟨B,hB,fun y hy e => b y hy ((M.pair_spec _ _ _).mpr (.inl e))⟩
    · exact u.all fun _ hy e => hx (e ▸ hy)

/-- A partial, single-valued enumeration on the model's own omega.
Its definability is a formula over model parameters, not meta-level choice. -/
def EnumDef (M : Model.{u}) (P : N M → M.obj → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → M.obj},
    Num A i → V A x → D A (fun t => P (i t) (x t))

def CodeRange {M : Model.{u}} (P : N M → M.obj → Prop) (x : M.obj) :=
  ∃ i : N M, P i x

def FirstIndex {M : Model.{u}} (P : N M → M.obj → Prop) (x : M.obj) (n : N M) :=
  P n x ∧ ∀ j : N M, j < n → ¬ P j x

theorem dFirstIndex {P : N M → M.obj → Prop} (d : EnumDef M P)
    {Γ : Type u} {A : Ctx M Γ} {x : Γ → M.obj} {n : Γ → N M}
    (vx : V A x) (vn : Num A n) : D A (fun t => FirstIndex P (x t) (n t)) := by
  apply (d vn vx).and
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt vn.up).imp (d j vx.up).neg

theorem range_first_index {P : N M → M.obj → Prop} (d : EnumDef M P)
    {x : M.obj} (k : CodeRange P x) : ∃ n : N M, FirstIndex P x n ∧ ∀ j, FirstIndex P x j → j = n := by
  obtain ⟨T,hT⟩ := sep M.omega (d (Num.norm (V.root M)) (V.const x))
  have e (i : N M) : M.mem i.v T ↔ P i x := by
    rw [hT,asN_v,and_iff_right i.ok]
  obtain ⟨i,hi⟩ := k
  obtain ⟨y,hy,hy'⟩ := M.foundation T (fun h => M.empty_spec _ (h ▸ (e i).mpr hi))
  let n : N M := ⟨y,((hT y).mp hy).1⟩
  have hn : FirstIndex P x n := ⟨(e n).mp hy, fun j hj a => hy' j.v hj ((e j).mpr a)⟩
  refine ⟨n,hn,fun j hj => ?_⟩
  rcases total j n with (eq|h)|(h)
  · exact eq
  · exact (hn.2 j h hj.1).elim
  · exact (hj.2 n h hn.1).elim

/-- The successor reserves zero as a genuine sentinel off the range. -/
def ShiftedIndex {M : Model.{u}} (P : N M → M.obj → Prop) (x : M.obj) : N M :=
  pick 0 fun i => ∃ n : N M, FirstIndex P x n ∧ i = S n

theorem numShiftedIndex {P : N M → M.obj → Prop} (d : EnumDef M P)
    {Γ : Type u} {A : Ctx M Γ} {x : Γ → M.obj} (v : V A x) :
    Num A (fun t => ShiftedIndex P (x t)) := by
  apply Num.pick (r:=fun t i => ∃ n : N M, FirstIndex P (x t) n ∧ i = S n)
  apply D.exN
  let n := Num.norm (V.last A.up)
  exact (dFirstIndex d v.up.up n).and ((Num.norm (V.last A)).up.eq n.s)

theorem shifted_index_graph {P : N M → M.obj → Prop} (d : EnumDef M P) (X : M.obj) :
    ∃ f, Maps M X M.omega f ∧ ∀ x, M.mem x X →
      read M f x = (ShiftedIndex P x).v := by
  exact realize X M.omega _ (numShiftedIndex d (V.root M)).v
    (fun x _ => (ShiftedIndex P x).ok)

theorem shifted_index_on_range {P : N M → M.obj → Prop} (d : EnumDef M P)
    {x : M.obj} (h : CodeRange P x) :
    ∃ n, FirstIndex P x n ∧ ShiftedIndex P x = S n := by
  obtain ⟨n,hn,unique⟩ := range_first_index d h
  refine ⟨n,hn,pick_spec ⟨n,hn,rfl⟩ ?_⟩
  rintro i ⟨j,hj,rfl⟩
  rw [unique _ hj]

theorem shifted_index_off_range {P : N M → M.obj → Prop}
    {x : M.obj} (h : ¬ CodeRange P x) :
    ShiftedIndex P x = 0 := by
  symm
  apply (pick_iff 0 (fun i => ∃ n : N M, FirstIndex P x n ∧ i = S n) 0).mpr
  exact .inr ⟨rfl,by rintro ⟨i,⟨n,hn,_⟩,_⟩; exact h ⟨n,hn.1⟩⟩

/-- Even an internally finite initial interval of a nonstandard omega is
avoided. The induction takes place in the model, not on external numerals. -/
theorem avoids_finite_indices {X U : M.obj} (u : Ultra M X U)
    (free : PointFree M U) {P : N M → M.obj → Prop} (d : EnumDef M P)
    (single : ∀ i x y, P i x → P i y → x = y) (n : N M) :
    Big M U fun x => ∀ i, i < n → ¬ P i x := by
  apply D.ind (r:=fun n => Big M U fun x => ∀ i, i < n → ¬ P i x) _
    (u.all fun _ _ i h => (lt0 i h).elim) _ n
  · apply dBig
    apply D.allN
    let i := Num.norm (V.last ((base M).up))
    exact (i.lt (Num.norm (V.root M)).up.up).imp (d i (V.last (base M)).up).neg
  · intro k ih
    by_cases h : ∃ p, P k p
    · obtain ⟨p,hp⟩ := h
      apply u.combine ih (free p)
      intro x _ prev hx i l hxi
      rcases ltS.mp l with rfl|t
      · exact hx (single _ x p hxi hp)
      · exact prev _ t hxi
    · apply u.mono ih
      intro x _ prev i l hxi
      rcases ltS.mp l with rfl|t
      · exact h ⟨x,hxi⟩
      · exact prev _ t hxi

theorem initial_segment_small {U : M.obj} (u : Ultra M M.omega U)
    (free : PointFree M U) (n : N M) :
    ¬ M.mem n.v U := by
  let P := fun (i : N M) (x : M.obj) => i.v = x
  have d : EnumDef M P := fun i x => i.v.eq x
  have e := avoids_finite_indices u free d (fun _ _ _ h k => h.symm.trans k) n
  intro h
  obtain ⟨x,hx,bad⟩ := u.witness (u.combine ((u.big_iff (u.sub h)).mpr h) e
    (r:=fun x => M.mem x n.v ∧ (∀ i, i < n → ¬ P i x)) (fun _ _ => And.intro))
  exact bad.2 ⟨x,hx⟩ bad.1 rfl

/-- Concentration on a coded range yields an internal free ultrafilter on
omega. No enumerated representative or arbitrary choice function is used. -/
theorem free_omega_of_enumerated_concentration {X U : M.obj}
    (u : Ultra M X U) (free : PointFree M U)
    {P : N M → M.obj → Prop} (d : EnumDef M P)
    (single : ∀ i x y, P i x → P i y → x = y)
    (range : Big M U (CodeRange P)) :
    ∃ f V, Maps M X M.omega f ∧ Ultra M M.omega V ∧ PointFree M V ∧
      (∀ x, M.mem x X → read M f x = (ShiftedIndex P x).v) ∧
      ∀ A, M.sub A M.omega → (M.mem A V ↔ M.mem (inv M X f A) U) := by
  obtain ⟨f,mf,ef⟩ := shifted_index_graph d X
  obtain ⟨UV,hV,e⟩ := push_along u mf
  refine ⟨f,UV,mf,hV,?_,ef,e⟩
  intro p
  apply (big_pull u hV mf e ((V.root M).eq (V.const p)).neg).mpr
  by_cases pnat : M.mem p M.omega
  · let i : N M := ⟨p,pnat⟩
    obtain hi|⟨n,hi⟩ := casesN i
    · apply u.mono range
      intro x hx h eq
      obtain ⟨j,_,hj⟩ := shifted_index_on_range d h
      have j0 : ShiftedIndex P x = i := N.ext ((ef x hx).symm.trans eq)
      exact sn j (hj.symm.trans (j0.trans hi))
    · by_cases t : ∃ y, P n y
      · obtain ⟨y,hy⟩ := t
        apply u.combine range (free y)
        intro x hx k hxy eq
        obtain ⟨j,hj,ks⟩ := shifted_index_on_range d k
        have ji : ShiftedIndex P x = i := N.ext ((ef x hx).symm.trans eq)
        have jn := injS (ks.symm.trans (ji.trans hi))
        exact hxy (single _ _ _ (jn ▸ hj.1) hy)
      · apply u.mono range
        intro x hx k eq
        obtain ⟨j,hj,ks⟩ := shifted_index_on_range d k
        have ji : ShiftedIndex P x = i := N.ext ((ef x hx).symm.trans eq)
        have jn := injS (ks.symm.trans (ji.trans hi))
        exact t ⟨x,jn ▸ hj.1⟩
  · exact u.all fun x hx eq => pnat (eq ▸ mf.2 x hx)

/-- The one remaining set-theoretic ingredient of enumeration avoidance:
there is no internally free ultrafilter on the actual model omega. -/
def NoFreeOmega (M : Model.{u}) :=
  ∀ V, Ultra M M.omega V → ¬ PointFree M V

theorem avoids_enumerations_of_no_free_omega {X U : M.obj} (u : Ultra M X U)
    (free : PointFree M U) (noFree : NoFreeOmega M) : AvoidsEnumerations M U := by
  intro P d single
  refine (u.decide (p:=CodeRange P) ?_).resolve_left ?_
  · apply D.exN
    exact d (Num.norm (V.last (base M))) (V.root M).up
  · intro range
    obtain ⟨_,V,_,hV,freeV,_,_⟩ := free_omega_of_enumerated_concentration u free d single range
    exact noFree V hV freeV

end IU862.Native
end
