import BallotList

/-! A right fold over the requested length builds the actual finite
name. The decoding equations also determine a name uniquely. -/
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

variable {o y s : V}

def brFold {o : V} (f : h.BR o) : h.BR o :=
  let l := BR.L h o
  let r := BR.R h o
  let j := l.comp l
  let m := r.comp l
  let next := (BR.S h o).comp (l.comp r)
  let pos := (h.brMinus o).comp (m.pair next)
  (BR.Z h o).prim ((BR.S h o).comp ((f.comp (j.pair pos)).pair (r.comp r)))

def brName {o : V} (f : h.BR o) : h.BR o :=
  (BR.R h o).pair ((h.brFold f).comp ((BR.I h o).pair (BR.R h o)))

theorem fold_index (f : h.BR o) (j m k t : BN M) (e : t ⊞ S k = m) :
    h.brFold f (h.bp (h.bp j m) (S k)) =
      S (h.bp (f (h.bp j t)) (h.brFold f (h.bp (h.bp j m) k))) := by
  have u : h.brMinus o (h.bp m (S k)) = t := by rw [← e,h.br_minus_add]
  simp only [brFold,BR.prim_s,BR.comp_app,BR.pair_app,BR.s,BR.l,BR.r,u]

def ListFits (f : h.BR o) (j t k p : BN M) :=
  BR.readList h o (h.bp p k) = Z ∧
  ∀ i : BN M, i ≺ k → BR.readList h o (h.bp p i) = S (f (h.bp j (t ⊞ i)))

def FitRel (f : h.BR o) (j t k p : V) :=
  (∃ w, M.Enc h.pairTable p k w ∧ M.App (BR.readList h o).g w M.zero) ∧
  ∀ i, M.E i k → ∃ v w b, M.AddTrace t i v ∧ M.Enc h.pairTable j v w ∧ M.App f.g w b ∧
    h.BHit (BR.readList h o).g p i b

theorem fit_rel (f : h.BR o) (j t k p : BN M) :
    h.FitRel f j.val t.val k.val p.val ↔ h.ListFits f j t k p := by
  constructor
  · rintro ⟨⟨_,e,a⟩,v⟩
    obtain rfl := h.enc_val e (h.benc p k)
    refine ⟨(BR.readList h o).eq _ _ a,?_⟩
    intro i hi
    obtain ⟨_,_,_,e,r,w,b⟩ := v _ hi
    obtain rfl := h.st_val t i e
    obtain rfl := h.enc_val r (h.benc j (t ⊞ i))
    obtain rfl := h.app_unique f.rt.1 w (f.app _)
    exact (h.bhit_bn _ _ _ _).mp b
  · rintro ⟨z,ok⟩
    have e := (BR.readList h o).app (h.bp p k)
    rw [z] at e
    refine ⟨⟨_,h.benc p k,e⟩,?_⟩
    intro i hi
    let l : BN M := ⟨i,(h.nat_props k.property).1 _ hi⟩
    exact ⟨_,_,_,h.st_trace t l,h.benc j (t ⊞ l),f.app _,(h.bhit_bn _ _ _ _).mpr (ok l hi)⟩

theorem fold_unique (f : h.BR o) (j m k : BN M) :
    ∀ t p : BN M, t ⊞ k = m → h.ListFits f j t k p →
      h.brFold f (h.bp (h.bp j m) k) = p := by
  let P := fun k w => ∀ t p, M.E t M.N → M.E p M.N → M.AddTrace t k m.val →
    h.FitRel f j.val t k p → w = p
  refine h.br_loop (h.brFold f) (h.bp j m)
    (fun k w => ∀ t p : BN M, t ⊞ k = m → h.ListFits f j t k p → w = p)
    P (by unfold P FitRel AddTrace Enc BHit; zf_form) ?_ ?_ ?_ k
  · intro i w
    constructor
    · intro u t p e fit
      have eq := h.st_trace t i
      rw [e] at eq
      exact Subtype.ext (u _ _ t.property p.property eq ((h.fit_rel _ _ _ _ _).mpr fit))
    · intro u t p ht hp e fit
      exact congrArg Subtype.val (u ⟨t,ht⟩ ⟨p,hp⟩
        (Subtype.ext (h.st_val ⟨t,ht⟩ i e).symm)
        ((h.fit_rel f j ⟨t,ht⟩ i ⟨p,hp⟩).mp fit))
  · intro t p _ fit
    rcases h.bcases p with rfl|⟨u,rfl⟩
    · simp [brFold]
    · obtain ⟨a,b,rfl⟩ := h.bsplit u
      have z := fit.1
      rw [BR.read_head] at z
      exact (h.bs_ne _ z).elim
  · intro l ih t p e fit
    have head := fit.2 Z (h.ord_zero l.property)
    rw [h.st_zero] at head
    rcases h.bcases p with rfl|⟨u,rfl⟩
    · rw [BR.read_nil] at head
      exact (h.bz_ne _ head).elim
    obtain ⟨a,b,rfl⟩ := h.bsplit u
    rw [BR.read_head,h.bs_eq] at head
    subst a
    have tail : h.ListFits f j (S t) l b := by
      have end' := fit.1
      rw [BR.read_tail] at end'
      refine ⟨end',?_⟩
      intro i hi
      have u := fit.2 (S i) (h.succ_below l.property hi)
      rw [BR.read_tail,h.st_succ] at u
      rw [h.st_sadd]
      exact u
    have e' : S t ⊞ l = m := by rw [h.st_sadd,← h.st_succ,e]
    rw [h.fold_index f j m l t e,ih _ _ e' tail]

theorem name_value (f : h.BR o) (j m : BN M) (print : h.Prints f j y)
    (code : h.BCode (BR.read h o).g y m.val s) :
    s = (h.brName f (h.bp j m)).val := by
  obtain ⟨p,e⟩ := code.2.1
  have hp := ((h.pairTable_spec _ _ _).mp e).2.1
  let t : BN M := ⟨p,hp⟩
  obtain rfl := h.enc_val e (h.benc m t)
  have fit : h.ListFits f j Z m t := by
    constructor
    · rcases h.bcases (BR.readList h o (h.bp t m)) with z|⟨b,z⟩
      · exact z
      have hit := (h.bhit_bn (BR.read h o) (h.bp m t) m b).mpr (by rw [BR.read_enc,z])
      exact (h.nonmem_self ((code.2.2 _ _ m.property b.property).mp hit).1).elim
    · intro i hi
      rw [h.st_zadd]
      have hit := (code.2.2 _ _ i.property (f (h.bp j i)).property).mpr ⟨hi,print _⟩
      have z := (h.bhit_bn (BR.read h o) (h.bp m t) i (f (h.bp j i))).mp hit
      rw [BR.read_enc] at z
      exact z
  have val := h.fold_unique f j m m Z t (h.st_zadd _) fit
  simp only [brName,BR.pair_app,BR.r,BR.comp_app,BR.ii,val]

end
end IU872.ZF.Ops.Model

