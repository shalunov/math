import ICFiniteCover

/-! Operations on precisely the elements of omega, with graph witnesses
for the internal induction used to prove each algebraic identity. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

noncomputable section

structure NN {z w : V} (h : ZF z w) where
  val : V
  nat : N w val

namespace NN
variable {h : ZF z w}

theorem ext {a b : NN h} (t : a.val = b.val) : a = b := by
  cases a; cases b; congr

instance : Zero (NN h) := ⟨⟨z,h.zero⟩⟩
def next (a : NN h) : NN h :=
  ⟨(h.next a.nat).choose,(h.next a.nat).choose_spec.1⟩
theorem step (a : NN h) : succ a.val a.next.val := (h.next a.nat).choose_spec.2
instance : One (NN h) := ⟨next 0⟩
instance : Add (NN h) := ⟨fun a b =>
  ⟨(h.sumExists a.nat b.nat).choose,(h.sumExists a.nat b.nat).choose_spec.1.1⟩⟩
instance : Mul (NN h) := ⟨fun a b =>
  ⟨(h.prodExists a.nat b.nat).choose,(h.prodExists a.nat b.nat).choose_spec.1.1⟩⟩

theorem add (a b : NN h) : nsum z w a.val b.val (a+b).val :=
  (h.sumExists a.nat b.nat).choose_spec.1
theorem mul (a b : NN h) : nprod w a.val b.val (a*b).val :=
  (h.prodExists a.nat b.nat).choose_spec.1

instance : LinearOrder (NN h) where
  le a b := sub a.val b.val
  lt a b := e a.val b.val
  le_refl _ := .refl _
  le_trans _ _ _ := sub.trans
  le_antisymm _ _ ab ba := ext (h.antisymm ab ba)
  lt_iff_le_not_ge a b := by
    refine ⟨fun ab => ⟨h.transNat b.nat _ ab,fun ba => h.irreflexive _ (ba _ ab)⟩,?_⟩
    intro u
    rcases h.tri a.nat b.nat with ab|eq|ba
    · exact ab
    · exact (u.2 (eq ▸ sub.refl a.val)).elim
    · exact (u.2 (h.transNat a.nat _ ba)).elim
  le_total a b := by
    rcases h.tri a.nat b.nat with ab|eq|ba
    · exact .inl (h.transNat b.nat _ ab)
    · exact .inl (eq ▸ sub.refl a.val)
    · exact .inr (h.transNat a.nat _ ba)
  toDecidableLE := Classical.decRel _

def Code (t : NN h → NN h) := ∃ f, play w f ∧ ∀ i, G f i.val (t i).val

theorem Code.ident : Code (fun i : NN h => i) := by
  obtain ⟨f,hf,pf⟩ := h.idGraph (.ofSet w) (Y := members w) (fun _ x => x)
  exact ⟨f,hf.1,fun i => (pf _ _).mpr ⟨i.nat,rfl⟩⟩

theorem Code.const (a : NN h) : Code (fun _ => a) := by
  obtain ⟨f,⟨hf,pf⟩,_⟩ := h.constExists a.nat
  exact ⟨f,hf,fun i => pf _ i.nat⟩

theorem Code.bin {a b : NN h → NN h} (ca : Code a) (cb : Code b)
    (op : NN h → NN h → NN h) (relation : V → V → V → Prop)
    (r : ∀ f g : V, D₂ (fun i t => ∃ x y, G f i x ∧ G g i y ∧ relation x y t))
    (p : ∀ x y : NN h, ∀ t, relation x.val y.val t ↔ t = (op x y).val) :
    Code (fun i => op (a i) (b i)) := by
  obtain ⟨f,hf,pf⟩ := ca
  obtain ⟨g,hg,pg⟩ := cb
  let P := fun i t => ∃ x y, G f i x ∧ G g i y ∧ relation x y t
  have eq (i : NN h) (t : V) : P i.val t ↔ t = (op (a i) (b i)).val := by
    constructor
    · rintro ⟨x,y,ix,iy,xy⟩
      rw [fn.unique hf ix (pf i) i.nat,fn.unique hg iy (pg i) i.nat] at xy
      exact (p _ _ _).mp xy
    · exact fun e => ⟨_,_,pf i,pg i,(p _ _ _).mpr e⟩
  obtain ⟨s,fs,ps⟩ := h.graph w w P (r f g) (by
    intro i ni
    let x : NN h := ⟨i,ni⟩
    exact ⟨_,⟨(op (a x) (b x)).nat,(eq x _).mpr rfl⟩,fun _ ht => (eq x _).mp ht.2⟩)
  exact ⟨s,fs,fun i => (ps _ _).mpr ⟨i.nat,(op (a i) (b i)).nat,(eq _ _).mpr rfl⟩⟩

theorem Code.add {a b : NN h → NN h} (ca : Code a) (cb : Code b) :
    Code (fun i => a i + b i) := by
  have : Nonempty V := ⟨z⟩
  exact ca.bin cb (· + ·) (nsum z w) (by intro f g; fm)
    (fun x y _ => ⟨fun r => h.sumUnique r (NN.add x y),fun eq => eq.symm ▸ NN.add x y⟩)

theorem Code.mul {a b : NN h → NN h} (ca : Code a) (cb : Code b) :
    Code (fun i => a i * b i) := by
  have : Nonempty V := ⟨z⟩
  exact ca.bin cb (· * ·) (nprod w) (by intro f g; fm)
    (fun x y _ => ⟨fun r => h.prodUnique r (NN.mul x y),fun eq => eq.symm ▸ NN.mul x y⟩)

theorem Code.ind {a b : NN h → NN h} (ca : Code a) (cb : Code b)
    (init : a 0 = b 0) (step : ∀ i, a i = b i → a i.next = b i.next) :
    ∀ i, a i = b i := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨f,hf,pf⟩ := ca
  obtain ⟨g,hg,pg⟩ := cb
  let P := fun i => ∀ t, G f i t → G g i t
  have eq (i : NN h) : P i.val ↔ a i = b i := by
    refine ⟨fun v => ext (fn.unique hg (v _ (pf i)) (pg i) i.nat),?_⟩
    intro e t ft
    rw [fn.unique hf ft (pf i) i.nat,e]
    exact pg i
  apply fun (q : ∀ i, N w i → P i) i => (eq i).mp (q _ i.nat)
  refine h.induct P (by fm) ((eq 0).mpr init) ?_
  intro i j ni ij ih
  let x : NN h := ⟨i,ni⟩
  rw [h.uniqueSucc ij x.step]
  exact (eq x.next).mpr (step x ((eq x).mp ih))

end NN
end
end IU842
