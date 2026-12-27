import SignedArithmetic1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {S z t v r f m L : M.obj} {a b c d : MagnitudeCut s}

def positiveCode (a : MagnitudeCut s) := M.ordered M.empty a.obj

theorem positive_rep (a : MagnitudeCut s) : Represents (positiveCode a) a 0 :=
  Parts.rep (.inl ⟨rfl,rfl⟩)

def SignedOrder (s : ScalarSystem M) (S f L : M.obj) :=
  M.Rel S S L (fun x y => ∃ v : MagnitudeCut s, joinVal M f x (positiveCode v) = y)

theorem signed_order (op : SignedAddition s S f) (l : SignedLine M s.Q s.R S) :
    ∃ L, SignedOrder s S f L := by
  obtain ⟨L,h⟩ := M.relate S S (push s.R (push M.empty (M.env f)))
    (fun v => ∃ i w, M.mem i (v 2) ∧ w = M.ordered (v 3) i ∧ Mult M (v 4) (v 0) w (v 1))
    (by unfold Mult; sets16410)
  change M.Rel S S L (fun x y => ∃ i w, M.mem i s.R ∧ w = M.ordered M.empty i ∧
    Mult M f x w y) at h
  obtain ⟨_,p,k⟩ := op.1
  refine ⟨L,h.1,fun x y hx hy => (h.2 _ _ hx hy).trans ?_⟩
  constructor
  · rintro ⟨i,_,u,rfl,w⟩
    let a : MagnitudeCut s := ⟨i,u⟩
    exact ⟨a,(binary_read p k hx ((positive_rep a).mem l)).mp w⟩
  rintro ⟨a,w⟩
  exact ⟨_,_,a.valid,rfl,(binary_read p k hx ((positive_rep a).mem l)).mpr w⟩

theorem Represents.equal (h : Represents z a b) (k : Represents t c d) (p : a+d = b+c) : z = t :=
  (h.transfer p).unique k

theorem line_order (l : SignedLine M s.Q s.R S) (op : SignedAddition s S f)
    (ord : SignedOrder s S f L) (h : Represents z a b) (k : Represents t c d) :
    M.atPair L z t ↔ a+d ≤ b+c := by
  rw [ord.2 _ _ (h.mem l) (k.mem l)]
  constructor
  · rintro ⟨i,rfl⟩
    have e := (op.2 _ _ _ _ _ _ h (positive_rep i)).cross k
    rw [show b+c = a+d+i by grind]
    exact val_left _ _
  intro r
  obtain ⟨i,e⟩ := val_diff r
  exact ⟨i,(op.2 _ _ _ _ _ _ h (positive_rep i)).equal k (by grind)⟩

structure RealLine (s : ScalarSystem M) (S f m L : M.obj) : Prop where
  signed : SignedLine M s.Q s.R S
  add : SignedAddition s S f
  mul : SignedProduct s S m
  order : SignedOrder s S f L

theorem real_line (s : ScalarSystem M) (l : SignedLine M s.Q s.R S) :
    ∃ f m L, RealLine s S f m L := by
  obtain ⟨f,a'⟩ := signed_addition s l
  obtain ⟨m,b'⟩ := signed_product s l
  obtain ⟨L,g⟩ := signed_order a' l
  exact ⟨f,m,L,l,a',b',g⟩

variable (o : RealLine s S f m L)

theorem RealLine.compare (o : RealLine s S f m L) (h : Represents z a b) (k : Represents t c d) :
    M.atPair L z t ↔ a+d ≤ b+c := line_order o.signed o.add o.order h k

theorem RealLine.reps (o : RealLine s S f m L) (hz : M.mem z S) :
    ∃ a b : MagnitudeCut s, Represents z a b := by
  obtain ⟨u,w,h⟩ := parts_of s o.signed hz
  exact ⟨u,w,h.rep⟩

end IU1796.History
