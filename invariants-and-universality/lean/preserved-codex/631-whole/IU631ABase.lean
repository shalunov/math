import IU631OpenWindow
import IU632ArityFinite
import IU631Law
import IU631Subset
open IU16410 IU823FO IU633FO Classical
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU631Arbitrary
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {n k : N M} {A B D₀ K P X Y T U R F g f t x y z : M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000


abbrev three (M : Model.{u}) : N M := S (S 1)
abbrev ProdQ (M : Model.{u}) (K : M.obj) := cart M (quot M) K
def Size (n : N M) (A X : M.obj) := M.sub X A ∧ Equinumerous M n.v X
def Unordered (n : N M) (A : M.obj) :=
  ∃ g, graph M.mem g (Size n A) (fun y => M.mem y A) ∧
    ∀ B, full M.mem B A → ∀ y, M.mem y A → ∃ X, Size n B X ∧ app M.mem g X y

theorem atG {a b : M.obj → Prop} (h : graph M.mem g a b) (e : a x) :
    b (read M g x) ∧ app M.mem g x (read M g x) := by
  obtain ⟨w,⟨bw,hw⟩,_⟩ := h.2 _ e
  rw [read_spec h hw]; exact ⟨bw,hw⟩

theorem canonG {a b : M.obj → Prop} (h : graph M.mem g a b) (p) :
    M.mem p g ↔ ∃ i, a i ∧ p = M.ordered i (read M g i) := by
  constructor
  · intro hp
    obtain ⟨i,j,hi,_,e⟩ := h.1 p hp
    exact ⟨i,hi,by rw [read_spec h (show app M.mem g i j from ⟨p,hp,e⟩)]; exact (op_iff M _ _ _).mp e⟩
  · rintro ⟨i,hi,rfl⟩
    exact (app_iff _ _ _ _).mp (atG h hi).2

theorem bijInj {a b : M.obj → Prop} (h : graph M.mem g a b)
    (u : ∀ y, b y → ∃! x, a x ∧ app M.mem g x y) (hx : a x) (hy : a y)
    (eq : read M g x = read M g y) : x = y :=
  (u _ (atG h hy).1).unique ⟨hx,eq ▸ (atG h hx).2⟩ ⟨hy,(atG h hy).2⟩

theorem from33 (h : (model M).full A B) : full M.mem B A := by
  obtain ⟨s,g,⟨⟨d,u,v⟩,inj⟩,o⟩ := h
  refine ⟨s,g,⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨x,y,e,hx,hy⟩ := (cart_spec (M:=M) _ _ _).mp (d _ hp)
    exact ⟨x,y,hx,hy,(op_iff _ _ _ _).mpr e⟩
  · intro x hx
    obtain ⟨y,a,b⟩ := v x hx
    exact ⟨y,⟨a,(app_iff _ _ _ _).mpr b⟩,fun _ e => u ((app_iff _ _ _ _).mp e.2) b⟩
  · intro y hy
    obtain ⟨x,a,b⟩ := o y hy
    exact ⟨x,⟨a,(app_iff _ _ _ _).mpr b⟩,fun _ e => inj _ _ _ ((app_iff _ _ _ _).mp e.2) b⟩

theorem to33 (h : full M.mem B A) : (model M).full A B := by
  obtain ⟨s,g,hg,o⟩ := h
  refine ⟨s,g,⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro p hp
    obtain ⟨x,y,hx,hy,e⟩ := hg.1 _ hp
    exact (cart_spec (M:=M) _ _ _).mpr ⟨x,y,(op_iff _ _ _ _).mp e,hx,hy⟩
  · intro x y z e d
    exact (read_spec hg ((app_iff _ _ _ _).mpr e)).symm.trans (read_spec hg ((app_iff _ _ _ _).mpr d))
  · intro x hx
    obtain ⟨y,⟨a,b⟩,_⟩ := hg.2 _ hx
    exact ⟨y,a,(app_iff _ _ _ _).mp b⟩
  · intro x y z e d
    have m := (read_spec hg ((app_iff _ _ _ _).mpr e)).trans (read_spec hg ((app_iff _ _ _ _).mpr d)).symm
    obtain ⟨_,_,hx,_,u⟩ := hg.1 _ e
    obtain ⟨_,_,hy,_,v⟩ := hg.1 _ d
    obtain ⟨rfl,rfl⟩ := op_inj ((op_iff M _ _ _).mp u)
    obtain ⟨rfl,rfl⟩ := op_inj ((op_iff M _ _ _).mp v)
    exact bijInj hg o hx hy m
  · intro y hy
    obtain ⟨x,⟨a,b⟩,_⟩ := o _ hy
    exact ⟨x,a,(app_iff _ _ _ _).mp b⟩

theorem sizeSet (n : N M) (A : M.obj) : ∃ B, ∀ x, M.mem x B ↔ Size n A x := by
  obtain ⟨B,h⟩ := sep (M:=M) (M.power A) (p:=Equinumerous M n.v)
    (by unfold Equinumerous graph ExistsUnique; simp only [op_iff,app_iff]; fo)
  exact ⟨B,fun x => by rw [h,M.power_spec]; rfl⟩

theorem fromSize (s : Size n A X) :
    ∃ t, InjTuple M n A t ∧ ∀ y, M.mem y X ↔ ∃ i, M.mem i n.v ∧ y = read M t i := by
  obtain ⟨g,m,i,o⟩ := Equinumerous.reads s.2
  obtain ⟨t,h,e⟩ := graph_exists_on n.v (B:=fun y => M.mem y A)
    ((V.const g).rd (V.root M)) (fun x hx => s.1 _ (m x hx))
  refine ⟨t,⟨h,fun a b ha hb k => i _ _ ha hb ?_⟩,?_⟩
  · rwa [read_spec h (e a ha),read_spec h (e b hb)] at k
  · intro y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := o _ hy
      exact ⟨x,hx,(read_spec h (e x hx)).symm⟩
    · rintro ⟨x,hx,rfl⟩
      rw [read_spec h (e x hx)]; exact m x hx

def ran (n : N M) (t : M.obj) := img M n.v (read M t)
theorem ranE (n : N M) (t x : M.obj) :
    M.mem x (ran n t) ↔ ∃ i, M.mem i n.v ∧ x = read M t i :=
  img_mem n.v ((V.const t).rd (V.root M)) _
theorem ranV (n : N M) : V (base M) (ran n) :=
  imgDef (f:=fun t => read M t) (V.const _) (by fo)
theorem ranSize (a : InjTuple M n A t) : Size n A (ran n t) := by
  refine ⟨?_,Equinumerous.of_definable ((V.const t).rd (V.root M))
    (fun i hi => (ranE _ _ _).mpr ⟨i,hi,rfl⟩) a.2 ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (ranE _ _ _).mp hx
    exact (Slot.entry a.1 hi).1
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (ranE _ _ _).mp hx
    exact ⟨i,hi,rfl⟩

theorem ordered (h : Unordered n A) : ∃ W, Witness M n A W := by
  obtain ⟨g,hg,r⟩ := h
  obtain ⟨S,hS⟩ := inj_set M n A
  obtain ⟨W,w,e⟩ := graph_exists_on S (B:=fun y => M.mem y A)
    ((V.const g).rd (ranV n)) (fun t ht => (atG hg (ranSize ((hS t).mp ht))).1)
  have d : (fun t => M.mem t S) = InjTuple M n A := funext fun _ => propext (hS _)
  rw [d] at w
  refine ⟨W,w,?_⟩
  intro B hb y hy
  obtain ⟨X,x,a⟩ := r _ hb _ hy
  obtain ⟨t,ht,b⟩ := fromSize x
  have eq : ran n t = X := M.ext _ _ fun z => (ranE _ _ _).trans (b z).symm
  have v := e t ((hS _).mpr (inj_mono ht hb.1))
  rw [eq,read_spec hg a] at v
  exact ⟨t,ht,v⟩

end IU631Arbitrary
