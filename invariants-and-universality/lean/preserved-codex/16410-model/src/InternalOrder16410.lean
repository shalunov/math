import Cofinalities16410

/-! Bounded well-order comparison by merging all compatible initial labelings.
Foundation and least-element arguments only use internally defined subsets. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {A k r : M.obj}

structure WellOrder (M : ZFCModel.{u}) (A r : M.obj) : Prop where
  trich : ∀ x y, M.mem x A → M.mem y A →
    x = y ∨ M.atPair r x y ∨ M.atPair r y x
  irr : ∀ x, M.mem x A → ¬M.atPair r x x
  least : ∀ B, M.sub B A → (∃ x, M.mem x B) →
    ∃ x, M.mem x B ∧ ∀ y, M.mem y B → ¬M.atPair r y x

def Labeling (M : ZFCModel.{u}) (A r k d g : M.obj) : Prop :=
  M.sub d A ∧ M.Map g d k ∧
  ∀ x i, M.atPair g x i →
    (∀ y, M.mem y A → M.atPair r y x → M.mem y d ∧ ¬M.atPair g y i) ∧
    ∀ j, M.mem j i → ∃ y, M.atPair r y x ∧ M.atPair g y j

theorem D.label (M : ZFCModel.{u}) (a r k d g : Nat) :
    M.D (fun s => M.Labeling (s a) (s r) (s k) (s d) (s g)) := by
  unfold Labeling
  sets16410

theorem Labeling.inj {d g : M.obj} (h : M.Labeling A r k d g) (w : M.WellOrder A r) :
    M.InjOn g d := by
  intro x y hx hy e
  have p := (h.2.1.2 _ hx).2
  have q := (h.2.1.2 _ hy).2
  rcases w.trich x y (h.1 _ hx) (h.1 _ hy) with v|v|v
  · exact v
  · exact ((h.2.2 _ _ q).1 _ (h.1 _ hx) v).2 (e ▸ p) |>.elim
  · exact ((h.2.2 _ _ p).1 _ (h.1 _ hy) v).2 (e.symm ▸ q) |>.elim

theorem Labeling.agree {d g e f x i j : M.obj} (h : M.Labeling A r k d g)
    (b : M.Labeling A r k e f) (w : M.WellOrder A r) (ok : M.Ordinal k)
    (gx : M.atPair g x i) (fx : M.atPair f x j) : i = j := by
  apply Classical.byContradiction
  intro n
  obtain ⟨B,hB⟩ := M.cut A (push g (M.env f))
    (fun s => ∃ a b, M.atPair (s 1) (s 0) a ∧ M.atPair (s 2) (s 0) b ∧ ¬a = b)
    (by sets16410)
  change ∀ z, M.mem z B ↔ M.mem z A ∧ ∃ a b, M.atPair g z a ∧ M.atPair f z b ∧ ¬a = b at hB
  obtain ⟨z,hz,min⟩ := w.least B (fun _ t => ((hB _).mp t).1)
    ⟨x,(hB _).mpr ⟨h.1 _ (pair_domain h.2.1 gx).1,_,_,gx,fx,n⟩⟩
  obtain ⟨_,a,c,p,q,ne⟩ := (hB z).mp hz
  rcases ok.2.2 _ _ (pair_domain h.2.1 p).2 (pair_domain b.2.1 q).2 with t|t|t
  · exact ne t
  · obtain ⟨y,lt,fy⟩ := (b.2.2 _ _ q).2 _ t
    have u := b.1 _ (pair_domain b.2.1 fy).1
    obtain ⟨hy,disj⟩ := (h.2.2 _ _ p).1 _ u lt
    have gy := (h.2.1.2 _ hy).2
    exact min y ((hB _).mpr ⟨u,_,_,gy,fy,fun e => disj (e ▸ gy)⟩) lt
  · obtain ⟨y,lt,gy⟩ := (h.2.2 _ _ p).2 _ t
    have u := h.1 _ (pair_domain h.2.1 gy).1
    obtain ⟨hy,disj⟩ := (b.2.2 _ _ q).1 _ u lt
    have fy := (b.2.1.2 _ hy).2
    exact min y ((hB _).mpr ⟨u,_,_,gy,fy,fun e => disj (e.symm ▸ fy)⟩) lt

theorem largest_labels (w : M.WellOrder A r) (ok : M.Ordinal k) :
    ∃ dom F, M.Labeling A r k dom F ∧ ∀ d g, M.Labeling A r k d g → M.sub d dom := by
  obtain ⟨dom,hD⟩ := M.cut A (push A (push r (M.env k)))
    (fun s => ∃ d g, M.Labeling (s 1) (s 2) (s 3) d g ∧ M.mem (s 0) d)
    (by apply D.some; apply D.some; apply D.both; apply D.label; apply D.atom)
  change ∀ x, M.mem x dom ↔ M.mem x A ∧ ∃ d g, M.Labeling A r k d g ∧ M.mem x d at hD
  have max (d g) (h : M.Labeling A r k d g) : M.sub d dom :=
    fun x hx => (hD _).mpr ⟨h.1 _ hx,_,_,h,hx⟩
  obtain ⟨v,hv⟩ := M.relate dom k (push A (push r (M.env k)))
    (fun s => ∃ d g, M.Labeling (s 2) (s 3) (s 4) d g ∧ M.atPair g (s 0) (s 1))
    (by apply D.some; apply D.some; apply D.both; apply D.label; apply D.atPair)
  change M.Rel dom k v (fun x i => ∃ d g, M.Labeling A r k d g ∧ M.atPair g x i) at hv
  obtain ⟨F,hF,e⟩ := select hv fun x hx => by
    obtain ⟨_,d,g,h,hd⟩ := (hD x).mp hx
    exact ⟨_,(h.2.1.2 _ hd).1,_,_,h,(h.2.1.2 _ hd).2⟩
  have ext {d g x i} (h : M.Labeling A r k d g) (p : M.atPair g x i) :
      M.atPair F x i := by
    have hx := max _ _ h _ (pair_domain h.2.1 p).1
    obtain ⟨_,_,b,q⟩ := e x hx
    rw [h.agree b w ok p q]
    exact (hF.2 _ hx).2
  refine ⟨dom,F,⟨fun x hx => ((hD _).mp hx).1,hF,?_⟩,max⟩
  intro x i p
  obtain ⟨d,g,h,q⟩ := e _ (pair_domain hF p).1
  rw [← map_at hF p]
  constructor
  · intro y hy lt
    obtain ⟨t,ne⟩ := (h.2.2 _ _ q).1 y hy lt
    refine ⟨max _ _ h _ t,?_⟩
    intro v
    have gy := (h.2.1.2 _ t).2
    exact ne (((map_at hF (ext h gy)).symm.trans (map_at hF v)) ▸ gy)
  · intro j hj
    obtain ⟨y,lt,gy⟩ := (h.2.2 _ _ q).2 j hj
    exact ⟨y,lt,ext h gy⟩

end IU16410.ZFCModel
