import Sockets1795

/-! Coding a key and an entire internal stream by one continuum label.
Bits indexed by the two socket graphs have disjoint supports. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}

theorem D.or (h : D c R p) (k : D c R q) : D c R (fun w => p w ∨ q w) :=
  (h.neg.and k.neg).neg.iff fun _ => by tauto

structure Coding (V O K Rl : S.{u}) extends Sockets V O where
  omega : O ∈ V
  kappa : K ∈ V
  reals : Rl ∈ V
  full : FullSubsets V O Rl
  bits : S.{u}
  bitsIn : bits ∈ V
  table : SetFunction K Rl bits
  onto : ∀ y ∈ Rl, ∃ i ∈ K, pairSet i y ∈ bits
  inj : ∀ y ∈ Rl, ∀ i ∈ K, ∀ j ∈ K, pairSet i y ∈ bits → pairSet j y ∈ bits → i.Equiv j
  streams : S.{u}
  streamsIn : streams ∈ V
  funs : FullFunctions V O K streams

theorem codingOf (c : Frame V m) (o : O ∈ V) (k : K ∈ V) (r : Rl ∈ V)
    (p : FullSubsets V O Rl) (b : SetBijection V K Rl) (s : Sockets V O) :
    Nonempty (Coding V O K Rl) := by
  obtain ⟨f,hf,h,u,i⟩ := b
  obtain ⟨g,hg,t⟩ := c.space o k
  exact ⟨s,o,k,r,p,f,hf,h,u,i,g,hg,t⟩

namespace Coding
variable (C : Coding V O K Rl) {a b s t l l' : S.{u}}

def bit (a i : S.{u}) := ∃ r ∈ Rl, pairSet a r ∈ C.bits ∧ i ∈ r

def mark (a s z : S.{u}) :=
  (∃ i ∈ O, pairSet i z ∈ C.tag ∧ C.bit a i) ∨
    (∃ i ∈ O, ∃ j ∈ O, pairSet (pairSet i j) z ∈ C.line ∧
      ∃ b ∈ K, pairSet i b ∈ s ∧ C.bit b j)

def label (a s l : S.{u}) :=
  ∃ r ∈ Rl, pairSet l r ∈ C.bits ∧ ∀ z ∈ O, z ∈ r ↔ C.mark a s z

theorem bitD (hx : T c R x) (hy : T c R y) : D c R (fun w => C.bit (x w) (y w)) :=
  (con c C.reals).some (((con c C.bitsIn).edge hx.wk (var c)).and (hy.wk.mem (var c)))

theorem markD (hx : T c R x) (hy : T c R y) (hz : T c R z) :
    D c R (fun w => C.mark (x w) (y w) (z w)) :=
  ((con c C.omega).some (((con c C.tagIn).edge (var c) hz.wk).and
    (C.bitD hx.wk (var c)))).or
    ((con c C.omega).some ((con c C.omega).some
      (((con c C.lineIn).edge ((var c).wk.pair (var c)) hz.wk.wk).and
        ((con c C.kappa).some ((hy.wk.wk.wk.edge (var c).wk.wk (var c)).and
          (C.bitD (var c) (var c).wk))))))

theorem labelD (hx : T c R x) (hy : T c R y) (hz : T c R z) :
    D c R (fun w => C.label (x w) (y w) (z w)) :=
  (con c C.reals).some (((con c C.bitsIn).edge hz.wk (var c)).and
    ((con c C.omega).all (((var c).mem (var c).wk).bi (C.markD hx.wk.wk hy.wk.wk (var c)))))

theorem hasLabel (c : Frame V m) (ha : a ∈ K) (hs : s ∈ C.streams) :
    ∃ l ∈ K, C.label a s l := by
  obtain ⟨r,hr,eq⟩ := separate c C.omega (C.mark a s)
    (C.markD (con c (c.down C.kappa ha)) (con c (c.down C.streamsIn hs)) (var c))
  have mR := (C.full r hr).mpr (PSet.subset_iff.mpr fun _ h => ((eq _).mp h).1)
  obtain ⟨l,hl,g⟩ := C.onto r mR
  exact ⟨l,hl,r,mR,g,fun z hz => (eq z).trans (and_iff_right hz)⟩

theorem readBit {r : S.{u}} (ha : a ∈ K) (hr : r ∈ Rl) (hf : pairSet a r ∈ C.bits) (i) :
    C.bit a i ↔ i ∈ r := by
  constructor
  · rintro ⟨u,hu,h,hi⟩
    exact (PSet.Mem.congr_right ((C.table.2 _ ha).2 _ hu _ hr h hf)).mp hi
  exact fun hi => ⟨r,hr,hf,hi⟩

theorem bitEq (c : Frame V m) (ha : a ∈ K) (hb : b ∈ K)
    (eq : ∀ i ∈ O, C.bit a i ↔ C.bit b i) : a.Equiv b := by
  obtain ⟨r,hr,h⟩ := (C.table.2 _ ha).1
  obtain ⟨u,hu,k⟩ := (C.table.2 _ hb).1
  have e : r.Equiv u := by
    apply PSet.Mem.ext
    intro i
    by_cases hi : i ∈ O
    · exact (C.readBit ha hr h i).symm.trans ((eq i hi).trans (C.readBit hb hu k i))
    have no (t) (ht : t ∈ Rl) := fun h' =>
      hi (PSet.subset_iff.mp ((C.full t (c.down C.reals ht)).mp ht) h')
    exact iff_of_false (no r hr) (no u hu)
  exact C.inj _ hu _ ha _ hb ((PSet.Mem.congr_left (pairSet_congr (.refl _) e)).mp h) k

theorem tagBit {i z : S.{u}} (hi : i ∈ O) (h : pairSet i z ∈ C.tag) :
    C.mark a s z ↔ C.bit a i := by
  constructor
  · rintro (⟨j,_,hj,r,hR,f,g⟩|⟨_,_,_,_,hj,_⟩)
    · exact ⟨r,hR,f,(PSet.Mem.congr_left (C.uniqueL _ _ _ hj h)).mp g⟩
    · exact (C.apart _ _ _ h hj).elim
  exact fun u => .inl ⟨_,hi,h,u⟩

theorem streamBit {i j z : S.{u}} (hs : SetFunction O K s) (hi : i ∈ O) (hj : j ∈ O)
    (hb : b ∈ K) (e : pairSet i b ∈ s) (h : pairSet (pairSet i j) z ∈ C.line) :
    C.mark a s z ↔ C.bit b j := by
  constructor
  · rintro (⟨_,_,hx,_⟩|⟨i',_,j',_,hx,y,hy,k,r,hr,f,g⟩)
    · exact (C.apart _ _ _ hx h).elim
    obtain ⟨ei,ej⟩ := groundPair_inj (C.uniqueR _ _ _ hx h)
    have ey := (hs.2 _ hi).2 _ hy _ hb
      ((PSet.Mem.congr_left (pairSet_congr ei (.refl _))).mp k) e
    exact ⟨r,hr,(PSet.Mem.congr_left (pairSet_congr ey (.refl _))).mp f,
      (PSet.Mem.congr_left ej).mp g⟩
  exact fun u => .inr ⟨_,hi,_,hj,h,b,hb,e,u⟩

theorem recoverLabel (c : Frame V m) (ha : a ∈ K) (hb : b ∈ K)
    (hs : s ∈ C.streams) (ht : t ∈ C.streams) (hl : l ∈ K)
    (h : C.label a s l) (k : C.label b t l) : a.Equiv b ∧ s.Equiv t := by
  obtain ⟨r,hr,er,u⟩ := h
  obtain ⟨v,hv,ev,w⟩ := k
  have eq (z) (hz : z ∈ O) : C.mark a s z ↔ C.mark b t z :=
    (u _ hz).symm.trans ((PSet.Mem.congr_right
      ((C.table.2 _ hl).2 _ hr _ hv er ev)).trans (w _ hz))
  constructor
  · apply C.bitEq c ha hb
    intro i hi
    obtain ⟨z,hz,pz⟩ := C.left _ hi
    exact (C.tagBit hi pz).symm.trans ((eq _ hz).trans (C.tagBit hi pz))
  have e := (C.funs _ (c.down C.streamsIn hs)).mp hs
  have f := (C.funs _ (c.down C.streamsIn ht)).mp ht
  have step (i) (hi : i ∈ O) (x) (hx : x ∈ K) (y) (hy : y ∈ K)
      (ix : pairSet i x ∈ s) (iy : pairSet i y ∈ t) : x.Equiv y := by
    apply C.bitEq c hx hy
    intro j hj
    obtain ⟨z,hz,pz⟩ := C.right _ hi _ hj
    exact (C.streamBit e hi hj hx ix pz).symm.trans
      ((eq _ hz).trans (C.streamBit f hi hj hy iy pz))
  apply graphEq (r := fun i x => pairSet i x ∈ s) ⟨e,fun _ _ _ _ => Iff.rfl⟩
  refine ⟨f,fun i hi x hx => ?_⟩
  constructor
  · intro h
    obtain ⟨y,hy,g⟩ := (e.2 _ hi).1
    exact (PSet.Mem.congr_left (pairSet_congr (.refl _) (step i hi y hy x hx g h))).mp g
  · intro h
    obtain ⟨y,hy,g⟩ := (f.2 _ hi).1
    exact (PSet.Mem.congr_left (pairSet_congr (.refl _) (step i hi x hx y hy h g))).mpr g

end Coding

end IU1795.Ordinary
end
