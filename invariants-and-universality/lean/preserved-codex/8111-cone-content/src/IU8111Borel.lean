import IU8111Projection

/-! Internal Borel events. A chart lists the points of a space as
objects in an ambient model set. Event codes are subsets of that set,
considered on those points only. The sigma-algebra rules therefore
require invariance under change of representatives, including values
away from the chart. Countable operations use an internal sequence. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}


structure Chart (M : Model.{u}) where
  X : Type u
  addr : X → M.obj
  box : M.obj
  bound : ∀ x, M.mem (addr x) box
  near : X → X → N M → Prop

namespace Chart
variable {C Dm : Chart M}

def test (C : Chart M) (E : M.obj) (x : C.X) := M.mem (C.addr x) E
def IsOpen (C : Chart M) (P : C.X → Prop) :=
  ∀ x, P x → ∃ n, ∀ y, C.near x y n → P y
def Has (C : Chart M) (S E : M.obj) := M.sub E C.box ∧ M.mem E S

structure Sigma (C : Chart M) (S : M.obj) : Prop where
  opens : ∀ E, M.sub E C.box → C.IsOpen (C.test E) → M.mem E S
  negate : ∀ E, C.Has S E → ∀ H, M.sub H C.box →
    (∀ x, C.test H x ↔ ¬ C.test E x) → M.mem H S
  inter : ∀ E H, C.Has S E → C.Has S H → ∀ K, M.sub K C.box →
    (∀ x, C.test K x ↔ C.test E x ∧ C.test H x) → M.mem K S
  union : ∀ G, (∀ i : N M, C.Has S (read M G i.v)) →
    ∀ E, M.sub E C.box → (∀ x, C.test E x ↔ ∃ i : N M, C.test (read M G i.v) x) →
    M.mem E S

def Borel (C : Chart M) (P : C.X → Prop) :=
  ∀ S, C.Sigma S → ∃ E, C.Has S E ∧ ∀ x, C.test E x ↔ P x

/-- Canonical restriction by separation. -/
def part (M : Model.{u}) (B : M.obj) (P : M.obj → Prop) :=
  pick M.empty (fun e => ∀ z, M.mem z e ↔ M.mem z B ∧ P z)

theorem part_spec {B : M.obj} {P : M.obj → Prop} (d : D (base M) P) :
    ∀ z, M.mem z (part M B P) ↔ M.mem z B ∧ P z := by
  obtain ⟨e,h⟩ := sep B d
  rw [part,pick_spec (p:=fun e => ∀ z, M.mem z e ↔ M.mem z B ∧ P z) h
    (fun _ t => M.ext _ _ fun z => (t z).trans (h z).symm)]
  exact h

theorem select_event (C : Chart M) {P : M.obj → Prop} (d : D (base M) P) :
    ∃ E, M.sub E C.box ∧ ∀ x, C.test E x ↔ P (C.addr x) := by
  obtain ⟨E,q⟩ := sep C.box d
  exact ⟨E,fun _ v => ((q _).mp v).1,fun x => (q _).trans (and_iff_right (C.bound x))⟩

theorem closed_inter {P Q : C.X → Prop} (p : C.Borel P)
    (q : C.IsOpen Q) {T : M.obj → Prop} (d : D (base M) T)
    (e : ∀ x, T (C.addr x) ↔ Q x) : C.Borel (fun x => P x ∧ ¬ Q x) := by
  intro S σ
  obtain ⟨U,hU,v⟩ := p S σ
  obtain ⟨Z,hZ,w⟩ := C.select_event d
  have op : C.IsOpen (C.test Z) := by
    have h : C.test Z = Q := funext fun x => propext ((w x).trans (e x))
    rwa [h]
  obtain ⟨H,hH,t⟩ := C.select_event (P:=fun z => ¬ M.mem z Z)
    ((V.root M).mem (V.const _)).neg
  have j := σ.negate Z ⟨hZ,σ.opens Z hZ op⟩ H hH t
  obtain ⟨K,hK,f⟩ := C.select_event (P:=fun z => M.mem z U ∧ M.mem z H)
    (((V.root M).mem (V.const _)).and ((V.root M).mem (V.const _)))
  exact ⟨K,⟨hK,σ.inter U H hU ⟨hH,j⟩ K hK f⟩,fun x =>
    (f x).trans (and_congr (v x) ((t x).trans (not_congr ((w x).trans (e x)))))⟩

structure Continuous (C Dm : Chart M) where
  map : C.X → Dm.X
  raw : M.obj → M.obj
  defn : ∀ {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj},
    V A f → V A (fun a => raw (f a))
  correct : ∀ x, raw (C.addr x) = Dm.addr (map x)
  mod : ∀ x n, ∃ m, ∀ y, C.near x y m → Dm.near (map x) (map y) n

namespace Continuous
variable (f : Continuous C Dm)
def back (E : M.obj) := part M C.box (fun z => M.mem (f.raw z) E)

theorem back_spec (E : M.obj) : ∀ z, M.mem z (f.back E) ↔
    M.mem z C.box ∧ M.mem (f.raw z) E :=
  part_spec ((f.defn (V.root M)).mem (V.const _))

theorem back_sub (E : M.obj) : M.sub (f.back E) C.box :=
  fun z h => ((f.back_spec E z).mp h).1

theorem back_test (E : M.obj) (x : C.X) : C.test (f.back E) x ↔ Dm.test E (f.map x) := by
  rw [test,f.back_spec,f.correct,and_iff_right (C.bound _)]
  rfl

theorem backD {g : Γ → M.obj} (u : V A g) : V A (fun z => f.back (g z)) := by
  apply V.pick (r:=fun a e => ∀ z, M.mem z e ↔ M.mem z C.box ∧ M.mem (f.raw z) (g a))
    (V.const _)
  apply D.all
  let z := V.last A.up
  exact (z.mem (V.last A).up).iff ((z.mem (V.const _)).and ((f.defn z).mem u.up.up))

theorem preimage {P : Dm.X → Prop} (p : Dm.Borel P) : C.Borel (fun x => P (f.map x)) := by
  intro S σ
  obtain ⟨T,v⟩ := sep (M.power Dm.box) ((f.backD (V.root M)).mem (V.const S))
  have toS (E) (h : Dm.Has T E) : C.Has S (f.back E) :=
    ⟨f.back_sub E,((v _).mp h.2).2⟩
  have fromS (E) (a : M.sub E Dm.box) (b : M.mem (f.back E) S) : M.mem E T :=
    (v E).mpr ⟨(M.power_spec _ _).mpr a,b⟩
  have t : Dm.Sigma T := by
    constructor
    · intro E h o
      apply fromS E h
      apply σ.opens _ (f.back_sub E)
      intro x r
      obtain ⟨n,l⟩ := o _ ((f.back_test E x).mp r)
      obtain ⟨m,g⟩ := f.mod x n
      exact ⟨m,fun y a => (f.back_test E y).mpr (l _ (g y a))⟩
    · intro E h H a e
      apply fromS H a
      apply σ.negate _ (toS E h) _ (f.back_sub H)
      intro x
      rw [f.back_test,f.back_test,e]
    · intro E H h g K a r
      apply fromS K a
      apply σ.inter _ _ (toS E h) (toS H g) _ (f.back_sub K)
      intro x
      rw [f.back_test,f.back_test,f.back_test,r]
    · intro G h E a r
      obtain ⟨J,w⟩ := seq_exists M (f:=fun i => f.back (read M G i.v))
        (f.backD ((V.const G).rd (Num.norm (V.root M)).v))
      apply fromS E a
      apply σ.union J (fun i => by rw [w]; exact toS _ (h i)) _ (f.back_sub E)
      intro x
      rw [f.back_test,r]
      exact exists_congr fun i => by rw [w,f.back_test]
  obtain ⟨E,h,e⟩ := p T t
  exact ⟨_,toS E h,fun x => (f.back_test E x).trans (e _)⟩

end Continuous
end Chart

end IU8111
