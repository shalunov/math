import IU862NativeProductGridBank

/-! Actual backward recursion of scalar-valued functions on the model's
Cantor space. Each stage sums its two physical cylinder refinements. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4300000
set_option maxRecDepth 5600

structure AdditiveMass (M : Model.{u}) (T zero add : M.obj) : Prop where
  zero_mem : M.mem zero T
  maps : Maps M (ProdObj M T T) T add
  zero_add : ∀ {x}, M.mem x T → Apply2 M add zero x = x
  add_zero : ∀ {x}, M.mem x T → Apply2 M add x zero = x
  assoc : ∀ {x y z}, M.mem x T → M.mem y T → M.mem z T →
    Apply2 M add (Apply2 M add x y) z = Apply2 M add x (Apply2 M add y z)
  comm : ∀ {x y}, M.mem x T → M.mem y T → Apply2 M add x y = Apply2 M add y x

theorem additive_mem {T z add a b : M.obj} (h : AdditiveMass M T z add)
    (ha : M.mem a T) (hb : M.mem b T) : M.mem (Apply2 M add a b) T :=
  h.maps.2 _ (pair_mem ha hb)

variable {Γ : Type u} {A : Ctx M Γ}

theorem rvChildTape {x : Γ → Real M} {n b : Γ → N M}
    (dx : RV A x) (dn : Num A n) (db : Num A b) :
    RV A (fun t => ChildTape M (x t) (n t) (b t)) := by
  apply FnV.tape
  unfold FnV
  let i := Num.norm (V.last A)
  exact Num.cond (i.eq dn.up) db.up.bool (dx.up.bit.call i)

def MergeValue (M : Model.{u}) (add f : M.obj) (n : N M) (x : M.obj) :=
  Apply2 M add (read M f (ChildTape M (view M x) n 0).v)
               (read M f (ChildTape M (view M x) n 1).v)

theorem vMergeValue (add : M.obj) {f x : Γ → M.obj} {n : Γ → N M}
    (df : V A f) (dn : Num A n) (dx : V A x) :
    V A (fun t => MergeValue M add (f t) (n t) (x t)) :=
  vApply2 add (df.rd (rvChildTape (RV.view dx) dn (Num.const 0)).v)
              (df.rd (rvChildTape (RV.view dx) dn (Num.const 1)).v)

def MergeAt (M : Model.{u}) (add f : M.obj) (n : N M) :=
  InternalGraph M (C M) (MergeValue M add f n)

theorem merge_graph (add f : M.obj) (n : N M) :
    GraphOn M (C M) (MergeAt M add f n) (MergeValue M add f n) :=
  internal_graph_spec (vMergeValue add (V.const f) (Num.const n) (V.root M))

theorem merge_read (add f : M.obj) (n : N M) (x : Real M) :
    read M (MergeAt M add f n) x.v =
      Apply2 M add (read M f (ChildTape M x n 0).v) (read M f (ChildTape M x n 1).v) := by
  rw [at_read (merge_graph add f n) ((C_spec _).mpr ⟨_,rfl⟩),MergeValue,view_eq]

theorem graphOn_eq {X g h : M.obj} {F H : M.obj → M.obj}
    (d : GraphOn M X g F) (e : GraphOn M X h H)
    (q : ∀ x, M.mem x X → F x = H x) : g = h := by
  apply M.ext
  intro z
  rw [d z,e z]
  apply exists_congr
  intro x
  exact and_congr_right fun hx => by rw [q x hx]

theorem maps_eq_at {X T f g : M.obj} (df : Maps M X T f) (dg : Maps M X T g)
    (e : ∀ x, M.mem x X → read M f x = read M g x) : f = g :=
  graphOn_eq df.1 dg.1 e

theorem merge_maps {T zero add f : M.obj} (h : AdditiveMass M T zero add)
    (df : Maps M (C M) T f) (n : N M) : Maps M (C M) T (MergeAt M add f n) := by
  apply maps_of_graph (merge_graph _ _ _)
  intro x _
  exact additive_mem h (df.2 _ ((C_spec _).mpr ⟨_,rfl⟩)) (df.2 _ ((C_spec _).mpr ⟨_,rfl⟩))

theorem vMergeAt (add : M.obj) {f : Γ → M.obj} {n : Γ → N M}
    (df : V A f) (dn : Num A n) : V A (fun t => MergeAt M add (f t) (n t)) := by
  apply V.spec (r:=fun t g => GraphOn M (C M) g (MergeValue M add (f t) (n t)))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    let x := V.last A.up.up
    exact (x.mem (V.const _)).and ((V.last A.up).up.eq
      (x.ord (vMergeValue add df.up.up.up dn.up.up.up x)))
  · exact fun t g => ⟨fun h => M.ext _ _ fun z => (h z).trans (merge_graph _ _ _ z).symm,
      by rintro rfl; exact merge_graph _ _ _⟩

def MergeTrace (M : Model.{u}) (T add : M.obj) (n : N M) (f b : M.obj) :=
  Maps M M.omega (MapSpace M (C M) T) b ∧ read M b n.v = f ∧
    ∀ i : N M, i < n → read M b i.v = MergeAt M add (read M b (S i).v) i

theorem dMergeTrace (T add : M.obj) {f b : Γ → M.obj} {n : Γ → N M}
    (df : V A f) (db : V A b) (dn : Num A n) :
    D A (fun t => MergeTrace M T add (n t) (f t) (b t)) := by
  apply D.and (dMaps db)
  apply D.and ((db.rd dn.v).eq df)
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt dn.up).imp ((db.up.rd i.v).eq (vMergeAt add (db.up.rd i.s.v) i))

theorem mergeTrace_exists {T zero add : M.obj} (h : AdditiveMass M T zero add)
    (n : N M) (f : M.obj) (df : M.mem f (MapSpace M (C M) T)) :
    ∃ b, MergeTrace M T add n f b := by
  apply D.ind (r:=fun n => ∀ f, M.mem f (MapSpace M (C M) T) → ∃ b, MergeTrace M T add n f b)
    _ _ _ n f df
  · apply D.all
    apply D.imp ((V.last (base M)).mem (V.const _))
    apply D.ex
    exact dMergeTrace T add (V.last (base M)).up (V.last _) (Num.norm (V.root M)).up.up
  · intro g dg
    obtain ⟨b,bm,be⟩ := realize M.omega (MapSpace M (C M) T) (fun _ => g)
      (V.const g) (fun _ _ => dg)
    exact ⟨b,bm,be _ (0 : N M).ok,fun i hi => (lt0 i hi).elim⟩
  · intro k ih f df
    let g := MergeAt M add f k
    have gd : M.mem g (MapSpace M (C M) T) :=
      (mapSpace_spec _ _ _).mpr (merge_maps h ((mapSpace_spec _ _ _).mp df) k)
    obtain ⟨b,bm,bt,br⟩ := ih _ gd
    let next : M.obj → M.obj := fun i => if i = (S k).v then f else read M b i
    have dn : V (base M) next :=
      V.ite ((V.root M).eq (V.const _)) (V.const _) ((V.const b).rd (V.root M))
    obtain ⟨u,um,ue⟩ := realize M.omega (MapSpace M (C M) T) next dn (by
      intro i hi
      unfold next
      split
      · exact df
      · exact bm.2 _ hi)
    refine ⟨u,um,by rw [ue _ (S k).ok]; exact ite_eq_left rfl,?_⟩
    intro i hi
    rw [ue _ i.ok,ue _ (S i).ok]
    unfold next
    rw [ite_eq_right (fun e => ne_of_lt hi (N.ext e))]
    rcases ltS.mp hi with rfl|hi
    · rw [ite_eq_left rfl,bt]
    · rw [ite_eq_right (fun e => ne_of_lt (ss.mpr hi) (N.ext e)),br i hi]

theorem mergeTrace_drop {T add f b : M.obj} {n : N M}
    (hb : MergeTrace M T add (S n) f b) :
    MergeTrace M T add n (MergeAt M add f n) b := by
  refine ⟨hb.1,?_,fun i hi => hb.2.2 i (ltS.mpr (.inr hi))⟩
  rw [hb.2.2 _ (next _),hb.2.1]

theorem mergeTrace_unique {T add : M.obj} (n : N M) :
    ∀ f b c, MergeTrace M T add n f b → MergeTrace M T add n f c →
      read M b (0 : N M).v = read M c (0 : N M).v := by
  apply D.ind (r:=fun n => ∀ f b c, MergeTrace M T add n f b → MergeTrace M T add n f c →
    read M b (0 : N M).v = read M c (0 : N M).v) _ _ _ n
  · apply D.all
    apply D.all
    apply D.all
    let f := (V.last (base M)).up.up
    let b := (V.last (base M).up).up
    let c := V.last (base M).up.up
    let k := (Num.norm (V.root M)).up.up.up
    exact (dMergeTrace T add f b k).imp ((dMergeTrace T add f c k).imp
      ((b.rd (Num.const (0 : N M)).v).eq (c.rd (Num.const (0 : N M)).v)))
  · intro f b c h g
    exact h.2.1.trans g.2.1.symm
  · intro n ih f b c hb hc
    exact ih _ _ _ (mergeTrace_drop hb) (mergeTrace_drop hc)

def Reduce (M : Model.{u}) (T add f : M.obj) (n : N M) :=
  pick M.empty (fun y => ∃ b, MergeTrace M T add n f b ∧ y = read M b (0 : N M).v)

theorem vReduce (T add : M.obj) {f : Γ → M.obj} {n : Γ → N M}
    (df : V A f) (dn : Num A n) : V A (fun t => Reduce M T add (f t) (n t)) := by
  apply V.pick (r:=fun t y => ∃ b, MergeTrace M T add (n t) (f t) b ∧ y = read M b (0 : N M).v)
    (V.const _)
  apply D.ex
  exact (dMergeTrace T add df.up.up (V.last _) dn.up.up).and
    ((V.last A).up.eq ((V.last _).rd (Num.const (0 : N M)).v))

theorem reduce_of_trace {T add f b : M.obj} {n : N M} (h : MergeTrace M T add n f b) :
    Reduce M T add f n = read M b (0 : N M).v := by
  apply pick_spec ⟨b,h,rfl⟩
  rintro y ⟨c,hc,rfl⟩
  exact mergeTrace_unique n _ _ _ hc h

theorem reduce_mem {T zero add f : M.obj} (h : AdditiveMass M T zero add)
    (df : M.mem f (MapSpace M (C M) T)) (n : N M) :
    M.mem (Reduce M T add f n) (MapSpace M (C M) T) := by
  obtain ⟨b,hb⟩ := mergeTrace_exists h n f df
  rw [reduce_of_trace hb]
  exact hb.1.2 _ (0 : N M).ok

theorem reduce_zero {T zero add f : M.obj} (h : AdditiveMass M T zero add)
    (df : M.mem f (MapSpace M (C M) T)) : Reduce M T add f 0 = f := by
  obtain ⟨b,hb⟩ := mergeTrace_exists h 0 f df
  exact (reduce_of_trace hb).trans hb.2.1

theorem reduce_succ {T zero add f : M.obj} (h : AdditiveMass M T zero add)
    (df : M.mem f (MapSpace M (C M) T)) (n : N M) :
    Reduce M T add f (S n) = Reduce M T add (MergeAt M add f n) n := by
  obtain ⟨b,hb⟩ := mergeTrace_exists h (S n) f df
  exact (reduce_of_trace hb).trans (reduce_of_trace (mergeTrace_drop hb)).symm

end IU862.Native.Iteration.Raw
end
