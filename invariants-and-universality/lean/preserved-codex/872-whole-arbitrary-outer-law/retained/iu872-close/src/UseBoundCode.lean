import UseBound

/-! The code of a prefix is the pair of its length and a finite list.
The list constructors are zero and the successor of a pair. The seed
program reads these codes by genuine primitive recursion. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000

noncomputable section
variable {o y n a q i v : V}

/-- A valid stage records its length as the first projection. -/
def BCode (q y n a : V) :=
  M.E n M.N ∧ (∃ p, M.Enc h.pairTable n p a) ∧
    ∀ i v, M.E i M.N → M.E v M.N → (h.BHit q a i v ↔ M.E i n ∧ M.App y i v)

theorem bcode_nat (e : h.BCode q y n a) : M.E a M.N := by
  obtain ⟨p,enc⟩ := e.2.1
  exact ((h.pairTable_spec _ _ _).mp enc).2.2.1

namespace BR
variable {h : M.Model}

def drop (h : M.Model) (o : V) : h.BR o :=
  let t := (R h o).comp (R h o)
  (I h o).prim (t.test (Z h o) ((R h o).comp ((pred h o).comp t)))

def readList (h : M.Model) (o : V) : h.BR o :=
  (drop h o).test (Z h o) ((S h o).comp ((L h o).comp ((pred h o).comp (drop h o))))

def read (h : M.Model) (o : V) : h.BR o :=
  (readList h o).comp (((R h o).comp (L h o)).pair (R h o))

@[simp] theorem read_enc (p i n : BN M) :
    read h o (h.bp (h.bp n p) i) = readList h o (h.bp p i) := by simp [read]

@[simp] theorem read_nil (p : BN M) : readList h o (h.bp h.bz p) = h.bz := by
  have zero : drop h o (h.bp h.bz p) = h.bz := by
    let P := fun j => ∃ k, M.Enc h.pairTable M.zero j k ∧ M.App (drop h o).g k M.zero
    have eq (j : BN M) : P j.val ↔ drop h o (h.bp h.bz j) = h.bz := by
      constructor
      · rintro ⟨k,e,a⟩
        obtain rfl := h.enc_val e (h.benc h.bz j)
        exact (drop h o).eq _ _ a
      · intro e
        exact ⟨_,h.benc h.bz j,show M.App _ _ h.bz.val from by simpa only [e] using (drop h o).app (h.bp h.bz j)⟩
    apply (eq p).mp
    refine h.nat_ind P (by unfold P Enc; zf_form) ((eq h.bz).mpr ?_) ?_ p.property
    · simp [drop]
    intro j hj ih
    let u : BN M := ⟨j,hj⟩
    have step := (eq u).mp ih
    apply (eq (h.bs u)).mpr
    unfold drop at step ⊢
    dsimp only at step ⊢
    rw [prim_s]
    apply test_z (by simp [step]) |>.trans
    simp
  exact (test_z zero).trans (z _)

@[simp] theorem read_head (p b : BN M) :
    readList h o (h.bp (h.bs (h.bp b p)) h.bz) = h.bs b := by
  have e : drop h o (h.bp (h.bs (h.bp b p)) h.bz) = h.bs (h.bp b p) := by simp [drop]
  exact (test_s e).trans (by simp [e])

theorem read_tail (p b i : BN M) :
    readList h o (h.bp (h.bs (h.bp b p)) (h.bs i)) = readList h o (h.bp p i) := by
  let w := h.bs (h.bp b p)
  let D := drop h o
  let P := fun j => ∃ k l v, M.Enc h.pairTable w.val (M.succ j) k ∧
    M.Enc h.pairTable p.val j l ∧ M.App D.g k v ∧ M.App D.g l v
  have eq (j : BN M) : P j.val ↔ D (h.bp w (h.bs j)) = D (h.bp p j) := by
    constructor
    · rintro ⟨k,l,v,a,c,r,s⟩
      obtain rfl := h.enc_val a (h.benc w (h.bs j))
      obtain rfl := h.enc_val c (h.benc p j)
      exact Subtype.ext ((h.app_unique D.rt.1 (D.app _) r).trans
        (h.app_unique D.rt.1 s (D.app _)))
    · intro e
      exact ⟨_,_,_,h.benc w (h.bs j),h.benc p j,D.app _,e.symm ▸ D.app _⟩
  have same : D (h.bp w (h.bs i)) = D (h.bp p i) := by
    apply (eq i).mp
    refine h.nat_ind P (by unfold P Enc; zf_form) ((eq h.bz).mpr ?_) ?_ i.property
    · unfold D drop
      dsimp only
      rw [prim_s]
      apply Eq.trans (test_s (j := h.bp b p) (by simp [w]))
      simp [w]
    intro j hj ih
    let u : BN M := ⟨j,hj⟩
    have step := (eq u).mp ih
    apply (eq (h.bs u)).mpr
    unfold D drop at step ⊢
    dsimp only at step ⊢
    rw [prim_s]
    conv => rhs; rw [prim_s]
    rw [step]
    rcases h.bcases ((drop h o) (h.bp p u)) with v|⟨a,v⟩
    · unfold drop at v
      rw [test_z (by simp [v]),test_z (by simp [v])]
      simp
    · unfold drop at v
      rw [test_s (j := a) (by simp [v]),test_s (j := a) (by simp [v])]
      simp
  change readList h o (h.bp w (h.bs i)) = _
  unfold D at same
  unfold readList
  rcases h.bcases (drop h o (h.bp p i)) with e|⟨a,e⟩
  · rw [test_z (same.trans e),test_z e]
    simp
  · rw [test_s (same.trans e),test_s e]
    simp [same]

end BR

/-- Every internal tape has such names at all internal lengths. -/
theorem bcode_exists (o : V) (hy : M.E y h.tape) (hn : M.E n M.N) :
    ∃ a, h.BCode (BR.read h o).g y n a := by
  let d := BR.readList h o
  let P := fun n => ∀ x, M.E x h.tape → ∃ p, M.E p M.N ∧ ∀ i v, M.E i M.N → M.E v M.N →
    (h.BHit d.g p i v ↔ M.E i n ∧ M.App x i v)
  have empty : P M.zero := by
    intro x _
    refine ⟨_,h.ind.1,?_⟩
    intro i v hi hv
    apply (h.bhit_bn d h.bz ⟨i,hi⟩ ⟨v,hv⟩).trans
    simp [d,show ¬ M.E i M.zero from h.empty]
  have step (j) (hj : M.E j M.N) (ih : P j) : P (M.succ j) := by
    intro x hx
    have fx := h.space_iff.mp hx
    obtain ⟨t,ft,et⟩ := h.function M.N M.two (fun i v => M.App x (M.succ i) v)
      (by zf_form) (fun i hi => by
        obtain ⟨v,hv,e,u⟩ := fx.2 _ (h.ind.2 _ hi)
        exact ⟨v,hv,e,fun _ _ => u _⟩)
    obtain ⟨p,hp,rd⟩ := ih _ (h.space_iff.mpr ft)
    obtain ⟨b,hb,xb,_⟩ := (h.space_iff.mp (h.tape_sub _ hx)).2 _ h.ind.1
    let w := h.bs (h.bp ⟨b,hb⟩ ⟨p,hp⟩)
    refine ⟨_,w.property,?_⟩
    intro i v hi hv
    rcases h.predecessor hi with rfl|⟨l,hl,rfl⟩
    · apply (h.bhit_bn d w h.bz ⟨v,hv⟩).trans
      unfold d w
      rw [BR.read_head,h.bs_eq]
      have zero : M.E M.zero (M.succ j) := by
        rcases h.compare_nat h.ind.1 hj with e|e
        · exact h.succ.mpr (.inl e)
        obtain rfl := (h.succ.mp e).resolve_left h.empty
        exact h.ord_next
      exact ⟨fun e => ⟨zero,(show b = v from congrArg Subtype.val e) ▸ xb⟩,
        fun e => Subtype.ext (h.app_unique fx xb e.2)⟩
    · apply (h.bhit_bn d w (h.bs ⟨l,hl⟩) ⟨v,hv⟩).trans
      unfold d w
      rw [BR.read_tail]
      apply ((h.bhit_bn d ⟨p,hp⟩ ⟨l,hl⟩ ⟨v,hv⟩).symm.trans (rd _ _ hl hv)).trans
      exact and_congr ⟨h.succ_below hj,h.ord_prev hj⟩
        ⟨fun a => ((et _ _).mp a).2.2,fun a => (et _ _).mpr ⟨hl,(h.app_mem fx a).2,a⟩⟩
  obtain ⟨p,hp,rd⟩ := h.nat_ind P (by unfold P BHit Enc; zf_form) empty step hn y hy
  refine ⟨_,hn,⟨_,h.benc ⟨n,hn⟩ ⟨p,hp⟩⟩,?_⟩
  intro i v hi hv
  rw [h.bhit_bn _ _ ⟨i,hi⟩ ⟨v,hv⟩,BR.read_enc,← h.bhit_bn (BR.readList h o) ⟨p,hp⟩ ⟨i,hi⟩ ⟨v,hv⟩]
  exact rd _ _ hi hv

end

end IU872.ZF.Ops.Model
