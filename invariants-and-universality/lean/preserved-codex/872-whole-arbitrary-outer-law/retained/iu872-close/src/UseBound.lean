import UsePrograms

/-! Arithmetic for finite evaluation. Each operation below comes with an
actual total graph in the archived relative recursion class. The subtype is
only notation for arguments of the existing internal graph. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000

noncomputable section

abbrev BN (M : Ops V) := M.El M.N

def bz : BN M := ⟨M.zero,h.ind.1⟩
def bs (a : BN M) : BN M := ⟨M.succ a.val,h.ind.2 _ a.property⟩
def bp (a b : BN M) : BN M :=
  ⟨(h.pair_table_total a.property b.property).choose,
    (h.pair_table_total a.property b.property).choose_spec.1⟩

theorem benc (a b : BN M) : M.Enc h.pairTable a.val b.val (h.bp a b).val :=
  (h.pair_table_total a.property b.property).choose_spec.2.1

theorem bcases (a : BN M) : a = h.bz ∨ ∃ b, a = h.bs b := by
  rcases h.predecessor a.property with eq|⟨b,hb,eq⟩
  · exact .inl (Subtype.ext eq)
  · exact .inr ⟨⟨b,hb⟩,Subtype.ext eq⟩

theorem bsplit (a : BN M) : ∃ b c, a = h.bp b c := by
  obtain ⟨b,c,e,_⟩ := h.unpair_total a.property
  obtain ⟨hb,hc,_⟩ := (h.pairTable_spec _ _ _).mp e
  exact ⟨⟨b,hb⟩,⟨c,hc⟩,Subtype.ext (h.enc_val e (h.benc ⟨b,hb⟩ ⟨c,hc⟩))⟩

@[simp] theorem bs_ne (a : BN M) : h.bs a ≠ h.bz :=
  fun e => h.succ_ne_zero (congrArg Subtype.val e)

@[simp] theorem bz_ne (a : BN M) : h.bz ≠ h.bs a := Ne.symm (h.bs_ne a)

@[simp] theorem bs_eq (a b : BN M) : h.bs a = h.bs b ↔ a = b :=
  ⟨fun e => Subtype.ext (h.succ_cancel (congrArg Subtype.val e)),congrArg _⟩

structure BR (o : V) where
  g : V
  rt : M.IsFun g M.N M.N ∧ h.TuringLe g o

namespace BR
variable {h : M.Model} {o : V}

instance : CoeFun (h.BR o) (fun _ => BN M → BN M) := ⟨fun x => x.rt.1.eval⟩

theorem app (r : h.BR o) (a : BN M) : M.App r.g a.val (r a).val := r.rt.1.rep.2 a

theorem eq (r : h.BR o) (a b : BN M) (e : M.App r.g a.val b.val) : r a = b :=
  Subtype.ext (h.app_unique r.rt.1 (r.app a) e)

def mkRec {P : V → Prop}
    (e : ∃ f, (M.IsFun f M.N M.N ∧ h.TuringLe f o) ∧ P f) : h.BR o :=
  ⟨e.choose,e.choose_spec.1⟩

theorem spec {P : V → Prop}
    (e : ∃ f, (M.IsFun f M.N M.N ∧ h.TuringLe f o) ∧ P f) : P (mkRec e).g :=
  e.choose_spec.2

def Z (h : M.Model) (o : V) := mkRec (h.rec_zero o)
def S (h : M.Model) (o : V) := mkRec (h.rec_succ o)
def I (h : M.Model) (o : V) := mkRec (h.rec_id o)
def L (h : M.Model) (o : V) := mkRec (h.rec_left o)
def R (h : M.Model) (o : V) := mkRec (h.rec_right o)
def comp (f g : h.BR o) := mkRec (h.rec_comp f.rt g.rt)
def pair (f g : h.BR o) := mkRec (h.rec_pair f.rt g.rt)
def prim (f g : h.BR o) := mkRec (h.rec_prim f.rt g.rt)

@[simp] theorem z (a : BN M) : Z h o a = h.bz :=
  (Z h o).eq _ _ (spec (h.rec_zero o) _ a.property)
@[simp] theorem s (a : BN M) : S h o a = h.bs a :=
  (S h o).eq _ _ (spec (h.rec_succ o) _ a.property)
@[simp] theorem ii (a : BN M) : I h o a = a :=
  (I h o).eq _ _ (spec (h.rec_id o) _ a.property)
@[simp] theorem l (a b : BN M) : L h o (h.bp a b) = a :=
  (L h o).eq _ _ (spec (h.rec_left o) (h.benc a b))
@[simp] theorem r (a b : BN M) : R h o (h.bp a b) = b :=
  (R h o).eq _ _ (spec (h.rec_right o) (h.benc a b))
@[simp] theorem comp_app (f g : h.BR o) (a : BN M) : f.comp g a = f (g a) :=
  (f.comp g).eq _ _ (spec (h.rec_comp f.rt g.rt) (g.app a) (f.app _))
@[simp] theorem pair_app (f g : h.BR o) (a : BN M) : f.pair g a = h.bp (f a) (g a) :=
  (f.pair g).eq _ _ (spec (h.rec_pair f.rt g.rt) (f.app a) (g.app a) (h.benc _ _))
@[simp] theorem prim_z (f g : h.BR o) (a : BN M) : f.prim g (h.bp a h.bz) = f a :=
  (f.prim g).eq _ _ ((spec (h.rec_prim f.rt g.rt)).1 (h.benc a h.bz) (f.app a))
@[simp] theorem prim_s (f g : h.BR o) (a n : BN M) :
    f.prim g (h.bp a (h.bs n)) = g (h.bp a (h.bp n (f.prim g (h.bp a n)))) :=
  (f.prim g).eq _ _ ((spec (h.rec_prim f.rt g.rt)).2 (h.benc _ _)
    ((f.prim g).app _) (h.benc _ _) (h.benc _ _) (g.app _) (h.benc a (h.bs n)))

def pred (h : M.Model) (o : V) : h.BR o :=
  ((Z h o).prim ((L h o).comp (R h o))).comp ((Z h o).pair (I h o))

def test (e a b : h.BR o) : h.BR o :=
  ((L h o).prim ((R h o).comp (L h o))).comp ((a.pair b).pair e)

@[simp] theorem pred_z : pred h o h.bz = h.bz := by simp [pred]
@[simp] theorem pred_s (a : BN M) : pred h o (h.bs a) = a := by simp [pred]

theorem test_z {e a b : h.BR o} {i : BN M} (u : e i = h.bz) : e.test a b i = a i := by
  simp [test,u]
theorem test_s {e a b : h.BR o} {i j : BN M} (u : e i = h.bs j) : e.test a b i = b i := by
  simp [test,u]

end BR

/-- Zero denotes a computation without an answer at this stage. -/
def BHit (r a i v : V) : Prop := ∃ k, M.Enc h.pairTable a i k ∧ M.App r k (M.succ v)

theorem bhit {o : V} (r : h.BR o) (a i : BN M) (v : V) :
    h.BHit r.g a.val i.val v ↔ ∃ hv : M.E v M.N, r (h.bp a i) = h.bs ⟨v,hv⟩ := by
  constructor
  · rintro ⟨k,e,rk⟩
    obtain rfl := h.enc_val e (h.benc a i)
    have hv := (h.nat_props (h.app_mem r.rt.1 rk).2).1 _ h.ord_next
    exact ⟨hv,r.eq _ _ rk⟩
  · rintro ⟨hv,eq⟩
    exact ⟨_,h.benc a i,show M.App r.g _ (h.bs ⟨v,hv⟩).val from eq ▸ r.app _⟩

theorem bhit_args {r a i v : V} (e : h.BHit r a i v) : M.E a M.N ∧ M.E i M.N := by
  obtain ⟨_,d,_⟩ := e
  obtain ⟨ha,hi,_⟩ := (h.pairTable_spec _ _ _).mp d
  exact ⟨ha,hi⟩

theorem bhit_bn {o : V} (r : h.BR o) (a i v : BN M) :
    h.BHit r.g a.val i.val v.val ↔ r (h.bp a i) = h.bs v :=
  (h.bhit _ _ _ _).trans ⟨fun ⟨_,u⟩ => u, fun u => ⟨v.property,u⟩⟩

theorem bhit_mem {o a i v : V} {r : h.BR o} (e : h.BHit r.g a i v) : M.E v M.N := by
  obtain ⟨_,_,a⟩ := e
  exact (h.nat_props (h.app_mem r.rt.1 a).2).1 _ h.ord_next

theorem bhit_det {o a i v w : V} {r : h.BR o} (e : h.BHit r.g a i v) (d : h.BHit r.g a i w) :
    v = w := by
  obtain ⟨k,b,t⟩ := e
  obtain ⟨k',b',t'⟩ := d
  obtain rfl := h.enc_val b b'
  exact h.succ_cancel (h.app_unique r.rt.1 t t')

end

end IU872.ZF.Ops.Model
