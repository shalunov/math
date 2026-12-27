import BallotDigits

/-! The suffix index j gives a total recursive binary stream with an
arbitrary fixed internal prefix. Its join with the oracle is computed
as a function of j and the requested position. -/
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

variable {o x y d' : V}

def Spells (o d : V) (n : BN M) (f : h.BR o) :=
  (∀ j i : BN M, i ≺ n → M.App d i.val (f (h.bp j i)).val) ∧
  ∀ j i : BN M, f (h.bp j (n ⊞ i)) = h.brDigit o (h.bp j i)

theorem ballot_extend (fd : M.IsFun d' a.val M.two) :
    ∃ x, M.E x h.tape ∧ M.Sub d' x := by
  let P := fun i v => M.App d' i v ∨ (¬ M.E i a.val ∧ v = M.zero)
  have all (i) (_hi : M.E i M.N) : ∃ v, M.E v M.two ∧ P i v ∧
      ∀ u, M.E u M.two → P i u → u = v := by
    by_cases hi : M.E i a.val
    · obtain ⟨v,hv,e,un⟩ := fd.2 _ hi
      exact ⟨_,hv,.inl e,fun _ _ r => un _ (r.resolve_right fun p => p.1 hi)⟩
    · exact ⟨_,h.zero_bit,.inr ⟨hi,rfl⟩,
        fun _ _ e => (e.resolve_left (fun t => hi (h.app_mem fd t).1)).2⟩
  obtain ⟨x,fx,ex⟩ := h.function _ _ P (by unfold P; zf_form) all
  refine ⟨x,h.space_iff.mpr fx,?_⟩
  intro t ht
  obtain ⟨i,v,hi,hv,rfl⟩ := fd.1 _ ht
  exact (ex _ _).mpr ⟨(h.nat_props a.property).1 _ hi,hv,.inl ht⟩

theorem spell_exists (o : V) (fd : M.IsFun d' a.val M.two) :
    ∃ f, h.Spells o d' a f := by
  obtain ⟨x,hx,dx⟩ := h.ballot_extend fd
  obtain ⟨c,code⟩ := h.bcode_exists o hx a.property
  let m := h.brK o a
  let I := BR.R h o
  let Q := (h.brMinus o).comp (m.pair I)
  let pre := (BR.pred h o).comp ((BR.read h o).comp ((h.brK o ⟨c,h.bcode_nat code⟩).pair I))
  let post := (h.brDigit o).comp ((BR.L h o).pair ((h.brMinus o).comp (I.pair m)))
  refine ⟨Q.test post pre,?_,?_⟩
  · intro j i hi
    obtain ⟨v,_,iv,_⟩ := fd.2 _ hi
    have hv := (h.app_mem (h.space_iff.mp (h.tape_sub _ hx)) (show M.App x i.val v from dx _ iv)).2
    let b : BN M := ⟨v,hv⟩
    have read := (h.bhit_bn (BR.read h o) ⟨c,h.bcode_nat code⟩ i b).mp
      ((code.2.2 _ _ i.property hv).mpr ⟨hi,dx _ iv⟩)
    have test : Q (h.bp j i) ≠ Z := by
      simpa only [Q,I,m,BR.comp_app,BR.pair_app,h.brK_app,BR.r] using
        (h.br_compare (o:=o) a i).mpr hi
    obtain ⟨u,eu⟩ := (h.bcases _).resolve_left test
    rw [BR.test_s eu]
    simp only [pre,I,BR.comp_app,BR.pair_app,h.brK_app,BR.r,read,BR.pred_s]
    exact iv
  · intro j i
    have test : Q (h.bp j (a ⊞ i)) = Z := by
      simp only [Q,I,m,BR.comp_app,BR.pair_app,h.brK_app,BR.r]
      exact Classical.byContradiction fun ne => h.st_not ((h.br_compare _ _).mp ne) (h.st_grow _ _)
    rw [BR.test_z test]
    simp only [post,I,m,BR.comp_app,BR.pair_app,h.brK_app,BR.r,BR.l]
    rw [h.st_comm a i,h.br_minus_add]

theorem spell_bit {f : h.BR o} (sp : h.Spells o d' a f)
    (fd : M.IsFun d' a.val M.two) (j i : BN M) : M.E (f (h.bp j i)).val M.two := by
  rcases h.st_lt_or i a with hi|hi
  · exact (h.app_mem fd (sp.1 _ _ hi)).2
  obtain ⟨t,rfl⟩ := h.st_diff hi
  rw [sp.2]
  exact h.digit_bit _ _ _

def Prints (f : h.BR o) (j : BN M) (x : V) :=
  ∀ i : BN M, M.App x i.val (f (h.bp j i)).val

theorem spell_tape {f : h.BR o} (sp : h.Spells o d' a f)
    (fd : M.IsFun d' a.val M.two) (j : BN M) :
    ∃ x, M.E x h.tape ∧ h.Prints f j x ∧ M.Sub d' x := by
  let P := fun i v => ∃ k, M.Enc h.pairTable j.val i k ∧ M.App f.g k v
  have eq (i : BN M) (v) : P i.val v ↔ v = (f (h.bp j i)).val := by
    constructor
    · rintro ⟨_,e,r⟩
      obtain rfl := h.enc_val e (h.benc j i)
      exact h.app_unique f.rt.1 r (f.app _)
    · rintro rfl
      exact ⟨_,h.benc _ _,f.app _⟩
  obtain ⟨x,fx,ex⟩ := h.function M.N M.two P (by unfold P Enc; zf_form)
    (fun i hi => ⟨_,h.spell_bit sp fd j ⟨i,hi⟩,(eq ⟨i,hi⟩ _).mpr rfl,
      fun _ _ => (eq ⟨i,hi⟩ _).mp⟩)
  have spells : h.Prints f j x := fun i => (ex _ _).mpr
    ⟨i.property,h.spell_bit sp fd _ _,(eq i _).mpr rfl⟩
  refine ⟨_,h.space_iff.mpr fx,spells,?_⟩
  intro t ht
  obtain ⟨i,v,hi,_,rfl⟩ := fd.1 _ ht
  let k : BN M := ⟨i,(h.nat_props a.property).1 _ hi⟩
  exact h.app_unique fd (sp.1 j k hi) (show M.App d' i v from ht) ▸ spells k

def weave (ho : M.E o h.tape) (f : h.BR o) : h.BR o :=
  let oracle : h.BR o := ⟨o,h.space_iff.mp (h.tape_sub _ ho),h.turing_refl _⟩
  let at' := (h.brHalf o).comp (BR.R h o)
  ((h.brParity o).comp (BR.R h o)).test (oracle.comp at')
    (f.comp ((BR.L h o).pair at'))

theorem weave_prints {f : h.BR o} {j : BN M} (ho : M.E o h.tape) (pt : h.Prints f j x)
    (flat : M.Flattens o x y) : h.Prints (h.weave ho f) j y := by
  intro i
  obtain ⟨a,b,hb,rfl⟩ := h.qr_decomp i
  let oracle : h.BR o := ⟨o,h.space_iff.mp (h.tape_sub _ ho),h.turing_refl _⟩
  rcases h.coin_case hb with z|z
  · obtain rfl : b = Z := Subtype.ext z
    rw [h.st_zero]
    have eq : h.weave ho f (h.bp j (D₂ a)) = oracle a := by
      simp [weave,BR.test,brHalf,brParity,h.qr_double,oracle]
    rw [eq]
    exact ((flat _ _ (h.twice_double a)).1 _).mp (oracle.app _)
  · obtain rfl : b = S Z := Subtype.ext z
    rw [h.st_succ,h.st_zero]
    have eq : h.weave ho f (h.bp j (S (D₂ a))) = f (h.bp j a) := by
      simp [weave,BR.test,brHalf,brParity,h.qr_zero _ (h.qr_double o a)]
    rw [eq]
    exact ((flat _ _ (h.twice_double a)).2 _).mp (pt a)

end
end IU872.ZF.Ops.Model

