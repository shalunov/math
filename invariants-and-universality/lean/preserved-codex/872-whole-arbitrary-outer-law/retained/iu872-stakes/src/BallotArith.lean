import BallotPrice

/-! The arithmetic used by the vote search has actual total graphs in
the archived recursion class. Even constants are obtained by internal
induction. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d i j k : BN M}
local notation "D₂" => h.stDouble
local notation "D₄" => h.stFour

variable {o : V}

theorem br_const (o : V) (a : BN M) : ∃ r : h.BR o, ∀ i, r i = a := by
  obtain ⟨U,eu⟩ := h.sep (h.space M.N M.N) (fun g => h.TuringLe g o)
    (FO.subst₂ (p := h.TuringLe) h.turing_fo .root .c)
  let P := fun n => ∃ g, M.E g U ∧ ∀ i, M.E i M.N → M.App g i n
  refine h.st_ind (fun n => ∃ r : h.BR o, ∀ i, r i = n) P (by unfold P; zf_form)
    ?_ ⟨BR.Z h o,BR.z⟩ ?_ a
  · intro n
    constructor
    · rintro ⟨g,hg,c⟩
      obtain ⟨fg,lg⟩ := (eu _).mp hg
      let r : h.BR o := ⟨g,h.space_iff.mp fg,lg⟩
      exact ⟨r,fun i => r.eq _ _ (c _ i.property)⟩
    · rintro ⟨r,e⟩
      refine ⟨r.g,(eu _).mpr ⟨h.space_iff.mpr r.rt.1,r.rt.2⟩,?_⟩
      intro i hi
      have p := r.app ⟨i,hi⟩
      rw [e] at p
      exact p
  · rintro n ⟨r,u⟩
    exact ⟨(BR.S h o).comp r,fun i => by simp [u]⟩

def brK (o : V) (a : BN M) : h.BR o := (h.br_const o a).choose

@[simp] theorem brK_app (a i : BN M) : h.brK o a i = a :=
  (h.br_const o a).choose_spec i

def brPlus (o : V) : h.BR o :=
  (BR.I h o).prim ((BR.S h o).comp ((BR.R h o).comp (BR.R h o)))

def brMinus (o : V) : h.BR o :=
  (BR.I h o).prim ((BR.pred h o).comp ((BR.R h o).comp (BR.R h o)))

def brTwice (o : V) : h.BR o := (h.brPlus o).comp ((BR.I h o).pair (BR.I h o))

def brPow (o : V) : h.BR o :=
  ((h.brK o (S Z)).prim ((h.brTwice o).comp ((BR.R h o).comp (BR.R h o)))).comp
    ((BR.Z h o).pair (BR.I h o))

theorem br_loop (r : h.BR o) (a : BN M) (P : BN M → BN M → Prop)
    (Q : V → V → Prop) (fo : M.FO (fun t : V × V => Q t.1 t.2))
    (spec : ∀ i j : BN M, Q i.val j.val ↔ P i j)
    (base : P Z (r (h.bp a Z)))
    (step : ∀ j, P j (r (h.bp a j)) → P (S j) (r (h.bp a (S j)))) (n : BN M) :
    P n (r (h.bp a n)) := by
  let p := fun j => ∃ k b, M.Enc h.pairTable a.val j k ∧ M.App r.g k b ∧ Q j b
  have fp : M.FO p := by
    unfold p
    apply FO.ex
    apply FO.ex
    refine .and (by unfold Enc; zf_form) (.and (by zf_form) ?_)
    exact FO.subst₂ (p := Q) fo (.prev (.prev .root)) .last
  refine h.st_ind (fun j => P j (r (h.bp a j))) p fp ?_ base step n
  intro j
  constructor
  · rintro ⟨_,_,e,f,u⟩
    obtain rfl := h.enc_val e (h.benc a j)
    obtain rfl := h.app_unique r.rt.1 f (r.app _)
    exact (spec _ _).mp u
  · exact fun u => ⟨_,_,h.benc a j,r.app _,(spec _ _).mpr u⟩

@[simp] theorem br_plus (a b : BN M) : h.brPlus o (h.bp a b) = a ⊞ b := by
  refine h.br_loop (h.brPlus o) a (fun i j => j = a ⊞ i) (M.AddTrace a.val)
    (by unfold AddTrace; zf_form) ?_ ?_ ?_ b
  · intro i j
    exact ⟨fun u => Subtype.ext (h.st_val a i u),fun u => u.symm ▸ h.st_trace a i⟩
  · simp [brPlus]
  · intro i ih
    simp only [brPlus,BR.prim_s,BR.comp_app,BR.r,BR.s,h.st_succ] at ih ⊢
    rw [ih]

@[simp] theorem br_double (a : BN M) : h.brTwice o a = D₂ a := by simp [brTwice,stDouble]

@[simp] theorem br_pow_z : h.brPow o Z = S Z := by simp [brPow]

@[simp] theorem br_pow_s (i : BN M) : h.brPow o (S i) = D₂ (h.brPow o i) := by simp [brPow]


theorem br_minus_data (a b : BN M) :
    (h.brMinus o (h.bp a b) = Z ∧ a ≼ b) ∨ b ⊞ h.brMinus o (h.bp a b) = a := by
  refine h.br_loop (h.brMinus o) a (fun i j => (j = Z ∧ a ≼ i) ∨ i ⊞ j = a)
    (fun i j => (j = M.zero ∧ M.Sub a.val i) ∨ M.AddTrace i j a.val)
    (by unfold AddTrace Sub; zf_form) ?_ (by simp [brMinus]) ?_ b
  · intro i j
    exact or_congr (and_congr ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩ Iff.rfl)
      ⟨fun t => Subtype.ext (h.st_val i j t).symm,fun e => by
        have p := h.st_trace i j; rw [e] at p; exact p⟩
  · intro i ih
    have eq : h.brMinus o (h.bp a (S i)) = BR.pred h o (h.brMinus o (h.bp a i)) := by
      simp only [brMinus, BR.prim_s, BR.comp_app, BR.r]
    rw [eq]
    rcases ih with ⟨u,v⟩|u
    · exact .inl ⟨by rw [u,BR.pred_z],fun _ t => h.succ.mpr (.inl (v _ t))⟩
    rcases h.bcases (h.brMinus o (h.bp a i)) with e|⟨j,e⟩
    · rw [e,h.st_zero] at u
      exact .inl ⟨by rw [e,BR.pred_z],by rw [← u]; exact fun _ t => h.succ.mpr (.inl t)⟩
    · rw [e,h.st_succ] at u
      exact .inr (by rw [e,BR.pred_s,h.st_sadd]; exact u)

theorem br_compare (a b : BN M) :
    h.brMinus o (h.bp a b) ≠ Z ↔ b ≺ a := by
  have go := h.br_minus_data (o:=o) a b
  constructor
  · intro ne
    have e := go.resolve_left (fun t => ne t.1)
    obtain ⟨j,ej⟩ := (h.bcases _).resolve_left ne
    rw [ej,h.st_succ] at e
    rw [← e]
    exact h.st_lts.mpr (h.st_grow _ _)
  · intro lt eq
    rcases go with g|g
    · exact h.st_not lt g.2
    · rw [eq,h.st_zero] at g
      exact h.nonmem_self (g ▸ lt)

theorem br_minus_add (a b : BN M) : h.brMinus o (h.bp (a ⊞ b) b) = a := by
  rcases h.br_minus_data (o:=o) (a ⊞ b) b with ⟨r,t⟩|e
  · have l : a ≼ Z := (h.st_mono b).mp (by rw [h.st_zadd]; exact t)
    exact r.trans (h.st_antisymm (h.st_zle _) l)
  · rw [h.st_comm a b] at e
    rw [h.st_comm a b]
    exact h.st_cancel e

end
end IU872.ZF.Ops.Model

