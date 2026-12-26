import IU823Ground

open IUActualGroundForcing IUActualGroundForcing.Membership
open ZFSet (pair)
open IU1082 (nat)
noncomputable section
namespace IU823
universe u v w
variable {M : U} {α : Type u} {β : Type v}

structure Box (Z : TransitiveZF M) (α : Type u) where
  c : α → U
  set : U
  ok : set ∈ M
  spec : ∀ z : U, z ∈ set ↔ ∃ x, c x = z

variable {Z : TransitiveZF M}

theorem Box.mem (B : Box Z α) (x : α) : B.c x ∈ M :=
  Z.transitive ((B.spec _).mpr ⟨x,rfl⟩) B.ok

def Box.prod (A : Box Z α) (B : Box Z β) : Box Z (α × β) where
  c a := pair (A.c a.1) (B.c a.2)
  set := ZFSet.prod A.set B.set
  ok := Z.basic.prod A.ok B.ok
  spec z := by
    rw [ZFSet.mem_prod]
    constructor
    · rintro ⟨a,ha,b,hb,e⟩
      obtain ⟨x,rfl⟩ := (A.spec a).mp ha
      obtain ⟨y,rfl⟩ := (B.spec b).mp hb
      exact ⟨(x,y),e.symm⟩
    · rintro ⟨⟨x,y⟩,rfl⟩
      exact ⟨_,(A.spec _).mpr ⟨x,rfl⟩,_,(B.spec _).mpr ⟨y,rfl⟩,rfl⟩

def Box.nat (Z : TransitiveZF M) : Box Z ℕ :=
  ⟨IU1082.nat,om,Z.omega,fun _ => ZFSet.mem_range⟩

def Box.el {s : U} (Z : TransitiveZF M) (hs : s ∈ M) : Box Z {x : U // x ∈ s} :=
  ⟨Subtype.val,s,hs,fun _ => ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩⟩

def D (A : Box Z α) (p : α → Prop) : Prop := ∃ b ∈ M, ∀ x, A.c x ∈ b ↔ p x
def V (A : Box Z α) (f : α → U) : Prop :=
  ∃ b ∈ M, ∀ x t, pair (A.c x) t ∈ b ↔ t = f x

variable {A : Box Z α} {B : Box Z β}
variable {p q : α → Prop} {f g : α → U}

theorem V.memM (h : V A f) (x : α) : f x ∈ M := by
  obtain ⟨b,hb,e⟩ := h
  have hp := Z.transitive ((e x _).mpr rfl) hb
  exact Z.transitive (ZFSet.mem_pair.mpr (.inr rfl))
    (Z.transitive (ZFSet.mem_pair.mpr (.inr rfl)) hp)

theorem D.congr (hp : D A p) (he : ∀ a, p a ↔ q a) : D A q :=
  (fun ⟨b,hb,h⟩ => ⟨b,hb,fun x => (h x).trans (he x)⟩) hp

theorem V.congr (hp : V A f) (he : ∀ a, f a = g a) : V A g := funext he ▸ hp

theorem D.sep (v : List U) (hv : ∀ t ∈ v, t ∈ M)
    (φ : Formula) (hs : φ.Scoped (v.length + 1))
    (he : ∀ x, φ.eval M (A.c x::v) ↔ p x) : D A p := by
  obtain ⟨s,hs',e⟩ := Z.sep A.ok v hv φ hs
  refine ⟨s,hs',fun x => (e _).trans ?_⟩
  exact (and_iff_right ((A.spec _).mpr ⟨x,rfl⟩)).trans (he x)

theorem V.build (h : ∀ x, f x ∈ M) (v : List U) (hv : ∀ t ∈ v, t ∈ M)
    (φ : Formula) (hs : φ.Scoped (v.length + 2))
    (he : ∀ x y, y ∈ M → (φ.eval M (y::A.c x::v) ↔ y = pair (A.c x) (f x))) :
    V A f := by
  have spec (x : α) (y : U) (hy : y ∈ M) :
      φ.Realize M (y::A.c x::v) ↔ y = pair (A.c x) (f x) :=
    (Z.truth (v:=y::A.c x::v) (by simp [hy,A.mem]; exact hv) hs).trans (he x y hy)
  obtain ⟨s,hs',e⟩ := Z.replacement A.set A.ok v hv φ hs (by
    intro a ha
    obtain ⟨x,rfl⟩ := (A.spec _).mp ha
    have hm := Z.basic.pair (A.mem x) (h x)
    exact ⟨_,⟨hm,(spec x _ hm).mpr rfl⟩,fun _ hz => (spec _ _ hz.1).mp hz.2⟩)
  refine ⟨s,hs',fun x t => ?_⟩
  rw [e]
  constructor
  · rintro ⟨hy,z,hz,hφ⟩
    obtain ⟨u,rfl⟩ := (A.spec _).mp hz
    obtain ⟨eq,eq'⟩ := ZFSet.pair_injective ((spec u _ hy).mp hφ)
    rw [← eq] at hφ
    exact (ZFSet.pair_injective ((spec x _ hy).mp hφ)).2
  · rintro rfl
    have hm := Z.basic.pair (A.mem x) (h x)
    exact ⟨hm,_,(A.spec _).mpr ⟨x,rfl⟩,(spec x _ hm).mpr rfl⟩

theorem D.and (hp : D A p) (hq : D A q) : D A (fun a => p a ∧ q a) := by
  obtain ⟨s,hs,e⟩ := hp
  obtain ⟨t,ht,j⟩ := hq
  apply D.sep [s,t] (by simp [hs,ht])
    (.conj (.mem (.var 0) (.var 1)) (.mem (.var 0) (.var 2))) (by rfl)
  exact fun x => and_congr (e x) (j x)

theorem D.not (hp : D A p) : D A (fun a => ¬ p a) := by
  obtain ⟨s,hs,e⟩ := hp
  apply D.sep [s] (by simp [hs]) (.neg (.mem (.var 0) (.var 1))) (by rfl)
  exact fun x => not_congr (e x)

theorem D.or (hp : D A p) (hq : D A q) : D A (fun a => p a ∨ q a) :=
  (hp.not.and hq.not).not.congr (by intro a; tauto)

theorem D.imp (hp : D A p) (hq : D A q) : D A (fun a => p a → q a) :=
  (hp.not.or hq).congr (by intro a; tauto)

theorem D.iff (hp : D A p) (hq : D A q) : D A (fun a => p a ↔ q a) :=
  ((hp.imp hq).and (hq.imp hp)).congr (by intro a; tauto)

theorem D.ex {r : α → β → Prop} (B : Box Z β)
    (h : D (A.prod B) (fun a => r a.1 a.2)) : D A (fun a => ∃ b, r a b) := by
  obtain ⟨s,hs,e⟩ := h
  apply D.sep [s,B.set] (by simp [hs,B.ok])
    (.bex (.var 2) (.mem (.pair (.var 1) (.var 0)) (.var 2))) (by rfl)
  intro x
  change (∃ y ∈ B.set, pair (A.c x) y ∈ s) ↔ _
  constructor
  · rintro ⟨y,hy,hm⟩
    obtain ⟨b,rfl⟩ := (B.spec _).mp hy
    exact ⟨b,(e (x,b)).mp hm⟩
  · rintro ⟨b,hb⟩
    exact ⟨_,(B.spec _).mpr ⟨b,rfl⟩,(e (x,b)).mpr hb⟩

theorem D.all {r : α → β → Prop} (B : Box Z β)
    (h : D (A.prod B) (fun a => r a.1 a.2)) : D A (fun a => ∀ b, r a b) :=
  (D.ex (r:=fun x y => ¬r x y) B h.not).not.congr fun x => by simp

theorem V.self (A : Box Z α) : V A A.c :=
  V.build A.mem [] (by simp) (.eq (.var 0) (.pair (.var 1) (.var 1)))
    (by rfl) (fun _ _ _ => Iff.rfl)

theorem V.const {t : U} (h : t ∈ M) : V A (fun _ => t) :=
  V.build (fun _ => h) [t] (by simp [h]) (.eq (.var 0) (.pair (.var 1) (.var 2)))
    (by rfl) (fun _ _ _ => Iff.rfl)


theorem V.pairing (hf : V A f) (hg : V A g) : V A (fun a => pair (f a) (g a)) := by
  have mem := fun a => Z.basic.pair (hf.memM a) (hg.memM a)
  obtain ⟨s,hs,e⟩ := hf
  obtain ⟨t,ht,j⟩ := hg
  apply V.build mem [s,t] (by simp [hs,ht])
    (.ex (.ex (.conj (.mem (.pair (.var 3) (.var 1)) (.var 4))
      (.conj (.mem (.pair (.var 3) (.var 0)) (.var 5))
        (.eq (.var 2) (.pair (.var 3) (.pair (.var 1) (.var 0)))))))) (by rfl)
  intro a y _
  change (∃ u ∈ M, ∃ v ∈ M, pair (A.c a) u ∈ s ∧ pair (A.c a) v ∈ t ∧
      y = pair (A.c a) (pair u v)) ↔ _
  constructor
  · rintro ⟨u,_,v,_,hu,hv,rfl⟩
    rw [(e a u).mp hu,(j a v).mp hv]
  · rintro rfl
    exact ⟨_,V.memM ⟨s,hs,e⟩ a,_,V.memM ⟨t,ht,j⟩ a,(e a _).mpr rfl,(j a _).mpr rfl,rfl⟩

theorem V.fst (A : Box Z α) (B : Box Z β) :
    V (A.prod B) (fun p => A.c p.1) := by
  apply V.build (A:=A.prod B) (fun x => A.mem x.1) [] (by simp)
    (.ex (.ex (.conj (.eq (.var 3) (.pair (.var 1) (.var 0)))
       (.eq (.var 2) (.pair (.var 3) (.var 1)))))) (by rfl)
  rintro ⟨a,b⟩ y _
  change (∃ u ∈ M, ∃ v ∈ M, pair (A.c a) (B.c b) = pair u v ∧
    y = pair (pair (A.c a) (B.c b)) u) ↔ _
  constructor
  · rintro ⟨u,_,v,_,e,h⟩
    rw [← (ZFSet.pair_injective e).1] at h
    exact h
  · exact fun h => ⟨_,A.mem a,_,B.mem b,rfl,h⟩

theorem V.snd (A : Box Z α) (B : Box Z β) :
    V (A.prod B) (fun p => B.c p.2) := by
  apply V.build (A:=A.prod B) (fun x => B.mem x.2) [] (by simp)
    (.ex (.ex (.conj (.eq (.var 3) (.pair (.var 1) (.var 0)))
       (.eq (.var 2) (.pair (.var 3) (.var 0)))))) (by rfl)
  rintro ⟨a,b⟩ y _
  change (∃ u ∈ M, ∃ v ∈ M, pair (A.c a) (B.c b) = pair u v ∧
    y = pair (pair (A.c a) (B.c b)) v) ↔ _
  constructor
  · rintro ⟨u,_,v,_,e,h⟩
    rw [← (ZFSet.pair_injective e).2] at h
    exact h
  · exact fun h => ⟨_,A.mem a,_,B.mem b,rfl,h⟩

theorem V.comp {r : β → α} (hf : V A f) (hr : V B (fun x => A.c (r x))) :
    V B (fun x => f (r x)) := by
  have m := hf.memM
  obtain ⟨s,hs,e⟩ := hf
  obtain ⟨t,ht,j⟩ := hr
  apply V.build (fun x => m (r x)) [s,t] (by simp [hs,ht])
    (.ex (.ex (.conj (.mem (.pair (.var 3) (.var 1)) (.var 5))
      (.conj (.mem (.pair (.var 1) (.var 0)) (.var 4))
        (.eq (.var 2) (.pair (.var 3) (.var 0))))))) (by rfl)
  intro x y _
  change (∃ u ∈ M, ∃ v ∈ M, pair (B.c x) u ∈ t ∧ pair u v ∈ s ∧ y = pair (B.c x) v) ↔ _
  constructor
  · rintro ⟨u,_,v,_,hu,hv,rfl⟩
    rw [(j x u).mp hu] at hv
    rw [(e _ _).mp hv]
  · exact fun h => ⟨_,A.mem _,_,m _,(j x _).mpr rfl,(e (r x) _).mpr rfl,h⟩

theorem V.up (hf : V A f) (B : Box Z β) :
    V (A.prod B) (fun x => f x.1) := hf.comp (r:=Prod.fst) (V.fst A B)

theorem V.mem (hf : V A f) (hg : V A g) : D A (fun x => f x ∈ g x) := by
  have m := hf.memM
  have n := hg.memM
  obtain ⟨s,hs,e⟩ := hf
  obtain ⟨t,ht,j⟩ := hg
  apply D.sep [s,t] (by simp [hs,ht])
    (.ex (.ex (.conj (.mem (.pair (.var 2) (.var 1)) (.var 3))
      (.conj (.mem (.pair (.var 2) (.var 0)) (.var 4))
        (.mem (.var 1) (.var 0)))))) (by rfl)
  intro x
  change (∃ u ∈ M, ∃ v ∈ M, pair (A.c x) u ∈ s ∧ pair (A.c x) v ∈ t ∧ u ∈ v) ↔ _
  constructor
  · rintro ⟨u,_,v,_,hu,hv,h⟩
    rwa [(e x u).mp hu,(j x v).mp hv] at h
  · exact fun h => ⟨_,m _,_,n _,(e x _).mpr rfl,(j x _).mpr rfl,h⟩

theorem V.eq (hf : V A f) (hg : V A g) : D A (fun x => f x = g x) := by
  obtain ⟨t,ht,j⟩ := hg
  exact (((V.self A).pairing hf).mem (V.const ht)).congr fun x => j x _

theorem D.comp {r : β → α} (hp : D A p) (hr : V B (fun x => A.c (r x))) :
    D B (fun x => p (r x)) := by
  obtain ⟨b,hb,e⟩ := hp
  exact (hr.mem (V.const hb)).congr fun a => e _

theorem D.up (hp : D A p) (B : Box Z β) :
    D (A.prod B) (fun x => p x.1) := hp.comp (r:=Prod.fst) (V.fst A B)

theorem D.set (hp : D A p) : ∃ b ∈ M, ∀ t, t ∈ b ↔ ∃ x, p x ∧ A.c x = t := by
  obtain ⟨s,hs,e⟩ := hp
  obtain ⟨b,hb,j⟩ := Z.sep A.ok [s] (by simp [hs]) (.mem (.var 0) (.var 1)) (by rfl)
  refine ⟨b,hb,fun t => (j t).trans ?_⟩
  change t ∈ A.set ∧ t ∈ s ↔ _
  constructor
  · rintro ⟨ht,h⟩
    obtain ⟨x,rfl⟩ := (A.spec _).mp ht
    exact ⟨x,(e x).mp h,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(A.spec _).mpr ⟨x,rfl⟩,(e x).mpr hx⟩

theorem V.of_def {r : α → β} (B : Box Z β)
    (h : D (A.prod B) (fun x => B.c x.2 = B.c (r x.1))) :
    V A (fun a => B.c (r a)) := by
  obtain ⟨s,hs,e⟩ := h.set
  refine ⟨s,hs,fun x y => (e _).trans ?_⟩
  constructor
  · rintro ⟨⟨a,b⟩,h1,h2⟩
    obtain ⟨h3,h4⟩ := ZFSet.pair_injective h2
    have hx := h
    obtain ⟨w,hw,ew⟩ := hx
    have hc : (A.prod B).c (x,b) = (A.prod B).c (a,b) := congrArg (fun z => pair z (B.c b)) h3.symm
    exact h4.symm.trans ((ew (x,b)).mp (hc.symm ▸ (ew (a,b)).mpr h1))
  · rintro rfl
    exact ⟨(x,r x),rfl,rfl⟩
end IU823
