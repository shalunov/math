import IU823Join
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

def cut (M : Model.{u}) (a : M.obj) (p : M.obj → Prop) :=
  pick M.empty (fun b => ∀ z, M.mem z b ↔ M.mem z a ∧ p z)

theorem cut_spec {p : M.obj → Prop} (a : M.obj) (d : D (base M) p) (z : M.obj) :
    M.mem z (cut M a p) ↔ M.mem z a ∧ p z := by
  obtain ⟨b,hb⟩ := sep a d
  rw [cut,pick_spec hb (fun c hc => M.ext c b fun x => (hc x).trans (hb x).symm)]
  exact hb z

theorem vcut {p : Γ → M.obj → Prop} (h : V A f)
    (d : D A.up (fun x => p x.1 x.2)) : V A (fun x => cut M (f x) (p x)) := by
  unfold cut
  apply V.pick (V.const _)
  apply D.all
  apply D.iff ((V.last _).mem (V.last _).up)
  apply D.and ((V.last _).mem h.up.up)
  apply D.pull (r:=fun x : (Γ × M.obj) × M.obj => (x.1.1,x.2)) d
  intro t ht
  rcases ht with rfl|⟨x,hx,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,.inr ⟨x,hx,rfl⟩,rfl⟩

def GraphOn (M : Model.{u}) (a : M.obj) (F : M.obj → M.obj) (s : M.obj) :=
  ∀ t, M.mem t s ↔ ∃ x, M.mem x a ∧ t = M.ordered x (F x)

theorem graph {F : M.obj → M.obj} (a : M.obj) (d : V (base M) F) :
    ∃ s, GraphOn M a F s := replace a ((V.root M).ord d)

theorem GraphOn.rd {F : M.obj → M.obj} {s x : M.obj} (h : GraphOn M a F s)
    (hx : M.mem x a) : read M s x = F x := by
  apply pick_spec (p:=M.atPair s x) ((h _).mpr ⟨x,hx,rfl⟩)
  intro y hy
  obtain ⟨z,_,e⟩ := (h _).mp hy
  obtain ⟨rfl,w⟩ := op_inj (M:=M) e
  exact w

def Into (M : Model.{u}) (a b : M.obj) (F : M.obj → M.obj) :=
  (∀ x, M.mem x a → M.mem (F x) b) ∧
  ∀ x y, M.mem x a → M.mem y a → F x = F y → x = y
def Emb (M : Model.{u}) (a b : M.obj) :=
  ∃ s, GraphOn M a (read M s) s ∧ Into M a b (read M s)

theorem emb {F : M.obj → M.obj} (d : V (base M) F) (i : Into M a b F) : Emb M a b := by
  obtain ⟨s,h⟩ := graph a d
  refine ⟨s,fun t => (h t).trans (exists_congr fun x => and_congr_right fun hx => ?_),
    fun x hx => ?_,fun x y hx hy e => ?_⟩
  · rw [h.rd hx]
  · rw [h.rd hx]; exact i.1 x hx
  · exact i.2 x y hx hy ((h.rd hx).symm.trans (e.trans (h.rd hy)))

theorem Emb.trans (i : Emb M a b) (j : Emb M b c) : Emb M a c := by
  obtain ⟨s,_,h⟩ := i
  obtain ⟨t,_,k⟩ := j
  exact emb (F:=fun x => read M t (read M s x)) (by fo)
    ⟨fun x hx => k.1 _ (h.1 x hx),fun x y hx hy e =>
      h.2 x y hx hy (k.2 _ _ (h.1 _ hx) (h.1 _ hy) e)⟩

def Count (M : Model.{u}) (a : M.obj) :=
  ∃ s, ∀ x, M.mem x a → ∃ i : N M, read M s i.v = x
def FiniteIn (M : Model.{u}) (a : M.obj) :=
  ∃ n : N M, ∃ s, ∀ x, M.mem x a → ∃ i : N M, i < n ∧ read M s i.v = x
def C (M : Model.{u}) := M.power M.omega
def Small (M : Model.{u}) (a : M.obj) := M.sub a (C M) ∧ Count M a
def Large (M : Model.{u}) (a : M.obj) := Small M a ∧ ¬ FiniteIn M a
def X (M : Model.{u}) := cut M (M.power (C M)) (fun a => Count M a ∧ ¬ FiniteIn M a)

theorem memX : M.mem a (X M) ↔ Large M a := by
  unfold X Large Small
  rw [cut_spec _ (by unfold Count FiniteIn; fo),M.power_spec,and_assoc]

theorem Count.sub (h : Count M a) (w : M.sub b a) : Count M b := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,fun x hx => hs x (w x hx)⟩

theorem counted {F : M.obj → M.obj} (d : V (base M) F)
    (h : ∀ x, M.mem x a → ∃ i : N M, F i.v = x) : Count M a := by
  obtain ⟨s,hs⟩ := graph M.omega d
  refine ⟨s,fun x hx => ?_⟩
  obtain ⟨i,rfl⟩ := h x hx
  exact ⟨i,hs.rd i.ok⟩

theorem bounded {F : M.obj → M.obj} (n : N M) (d : V (base M) F)
    (h : ∀ x, M.mem x a → ∃ i : N M, i < n ∧ F i.v = x) : FiniteIn M a := by
  obtain ⟨s,hs⟩ := graph M.omega d
  refine ⟨n,s,fun x hx => ?_⟩
  obtain ⟨i,hi,rfl⟩ := h x hx
  exact ⟨i,hi,hs.rd i.ok⟩

theorem countPair {F : M.obj → M.obj → M.obj}
    (d : ∀ {Δ : Type u} {B : Ctx M Δ} {f g : Δ → M.obj}, V B f → V B g →
      V B (fun x => F (f x) (g x)))
    (u : Count M a) (v : Count M b)
    (h : ∀ z, M.mem z c → ∃ x y, M.mem x a ∧ M.mem y b ∧ F x y = z) :
    Count M c := by
  obtain ⟨s,hs⟩ := u
  obtain ⟨t,ht⟩ := v
  apply counted (F:=fun z => F (read M s (lo (asN M z)).v) (read M t (hi (asN M z)).v))
    (by apply d <;> fd)
  intro z hz
  obtain ⟨x,y,hx,hy,rfl⟩ := h _ hz
  obtain ⟨i,rfl⟩ := hs _ hx
  obtain ⟨j,rfl⟩ := ht _ hy
  exact ⟨cp i j,by rw [asN_v,lo_cp,hi_cp]⟩

def un (M : Model.{u}) (a b : M.obj) := M.sUnion (M.pair a b)
theorem memUn : M.mem c (un M a b) ↔ M.mem c a ∨ M.mem c b := by
  rw [un,M.union_spec]
  constructor
  · rintro ⟨z,hz,h⟩
    rcases (M.pair_spec _ _ _).mp hz with rfl|rfl
    · exact .inl h
    · exact .inr h
  · exact fun h => h.elim (fun k => ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),k⟩)
        (fun k => ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),k⟩)

theorem Count.un (u : Count M a) (v : Count M b) : Count M (IU323.un M a b) := by
  obtain ⟨s,hs⟩ := u
  obtain ⟨t,ht⟩ := v
  apply counted (F:=fun z => if hi (asN M z) = 0 then read M s (lo (asN M z)).v
    else read M t (lo (asN M z)).v) (by apply V.ite <;> fd)
  intro z hz
  rcases memUn.mp hz with h|h
  · obtain ⟨i,rfl⟩ := hs _ h
    exact ⟨cp i 0,by simp only [asN_v,hi_cp,lo_cp,ite_true]⟩
  · obtain ⟨i,rfl⟩ := ht _ h
    exact ⟨cp i 1,by simp only [asN_v,hi_cp,lo_cp,ite_eq_right nz]⟩

end IU323
