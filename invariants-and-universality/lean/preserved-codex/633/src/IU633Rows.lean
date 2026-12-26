import IU633Chan
open IU16410 IU823FO Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

def H (M : Model.{u}) (e q a : M.obj) :=
  pick M.empty fun y => ∃ t, read M e (M.ordered q a) = M.ordered y t
def T (M : Model.{u}) (e q a : M.obj) :=
  pick M.empty fun t => ∃ y, read M e (M.ordered q a) = M.ordered y t

theorem hDef {x y : Γ → M.obj} (e : M.obj) (h : V C x) (k : V C y) :
    V C (fun t => H M e (x t) (y t)) := by
  unfold H
  apply V.pick (V.const _); fo
theorem tDef {x y : Γ → M.obj} (e : M.obj) (h : V C x) (k : V C y) :
    V C (fun t => T M e (x t) (y t)) := by
  unfold T
  apply V.pick (V.const _); fo

variable {Q K A e L p w : M.obj}

structure Rows (M : Model.{u}) (Q K A e L p w : M.obj) : Prop where
  qset : QuotSet M Q
  ord : (model M).ordinal K
  sub : M.sub A (cart M Q K)
  bij : (model M).emb e (cart M Q K) A
  full : (model M).full Q L
  basept : M.mem p L
  const : ∀ x, M.mem x L →
    (model M).vec e M.empty (1 : N M).v ((model M).index K M.empty (1 : N M).v) x w

namespace Rows
variable (r : Rows M Q K A e L p w)
include r
theorem pair {x a : M.obj} (hx : M.mem x L) (ha : M.mem a K) :
    M.mem (H M e x a) Q ∧ M.mem (T M e x a) K ∧
    M.mem (M.ordered (H M e x a) (T M e x a)) A ∧
    (model M).edge e x a (H M e x a) (T M e x a) := by
  obtain ⟨b,hb⟩ := read_mem (M:=M) r.bij.1
    ((cart_spec (M:=M) _ _ _).mpr ⟨x,a,rfl,r.full.1 _ hx,ha⟩)
  obtain ⟨y,t,eq,hy,ht⟩ := (cart_spec (M:=M) _ _ _).mp (r.sub _ b)
  have h : H M e x a = y := by
    unfold H
    apply pick_spec ⟨t,eq⟩
    rintro z ⟨u,f⟩
    exact (op_inj (M:=M) (f.symm.trans eq)).1
  have k : T M e x a = t := by
    unfold T
    apply pick_spec ⟨y,eq⟩
    rintro z ⟨u,f⟩
    exact (op_inj (M:=M) (f.symm.trans eq)).2
  rw [h,k,← eq]
  rw [eq] at hb
  exact ⟨hy,ht,b,hb⟩

theorem sameTag {x a : M.obj} (hx : M.mem x L) (ha : M.mem a K) :
    T M e x a = T M e p a := by
  have b := (r.pair r.basept ha).2.1
  have z : M.empty ≠ (1 : N M).v := fun h => nz (N.ext h.symm)
  have use {q} (hq : M.mem q L) := ((model M).decode z r.bij.1.2.1 (r.const _ hq) ha b
    (r.pair hq ha).2.2.2 (r.pair hq b).2.2.2).1
  exact (use hx).mp ((use r.basept).mpr rfl)

theorem equal {x a b : M.obj} (hx : M.mem x L) (ha : M.mem a K) (hb : M.mem b K) :
    H M e x a = H M e x b ↔ H M e p a = H M e p b := by
  have z : M.empty ≠ (1 : N M).v := fun h => nz (N.ext h.symm)
  have use {q} (hq : M.mem q L) := ((model M).decode z r.bij.1.2.1 (r.const _ hq) ha hb
    (r.pair hq ha).2.2.2 (r.pair hq hb).2.2.2).2
  exact (use hx).symm.trans (use r.basept)

theorem disjoint {a b : M.obj} (ha : M.mem a K) (hb : M.mem b K)
    (h : H M e p a = H M e p b) (t : T M e p a = T M e p b) : a = b := by
  have x := (r.pair r.basept ha).2.2.2
  rw [h,t] at x
  exact (op_inj (M:=M) (r.bij.2 _ _ _ x (r.pair r.basept hb).2.2.2)).2

theorem fullRow {a : M.obj} (ha : M.mem a K) :
    (model M).full Q (img M L (fun x => H M e x a)) := by
  apply full_img (hDef e (V.root _) (V.const _)) r.full (fun _ hx => (r.pair hx ha).1)
  intro x y hx hy eq
  have k := (r.pair hx ha).2.2.2
  rw [eq,(r.sameTag hx ha).trans (r.sameTag hy ha).symm] at k
  exact (op_inj (M:=M) (r.bij.2 _ _ _ k (r.pair hy ha).2.2.2)).1

end Rows

def keys (M : Model.{u}) (K e p : M.obj) := img M K (H M e p)
def chosen (M : Model.{u}) (K e p d : M.obj) := first M K (H M e p) d
def side (M : Model.{u}) (K e L p d : M.obj) :=
  img M L (fun x => H M e x (chosen M K e p d))
def tags (M : Model.{u}) (K e p d : M.obj) :=
  cutSet M K fun b => ∃ a, M.mem a K ∧ H M e p a = d ∧ T M e p a = b
def allTags (M : Model.{u}) (K e p : M.obj) := img M K (T M e p)

theorem tags_mem (K e p d b : M.obj) : M.mem b (tags M K e p d) ↔
    M.mem b K ∧ ∃ a, M.mem a K ∧ H M e p a = d ∧ T M e p a = b := by
  apply cut_mem
  repeat' first | with_reducible apply hDef | with_reducible apply tDef | fo1

theorem keyDef (M : Model.{u}) (e p : M.obj) : V (base M) (H M e p) :=
  hDef e (V.const _) (V.root _)

theorem sidesDef (M : Model.{u}) (K e L p : M.obj) : V (base M)
    (fun d => M.ordered (side M K e L p d) (tags M K e p d)) := by
  apply V.ord
  · unfold side chosen
    apply imgDef (V.const _)
    exact hDef _ (V.last _) (firstDef _ (keyDef _ _ _) (V.root _).up.up.up)
  · unfold tags
    apply cutDef (V.const _)
    repeat' first | with_reducible apply hDef | with_reducible apply tDef | fo1

namespace Rows
variable (r : Rows M Q K A e L p w)
include r
theorem rectangle {d : M.obj} (hd : M.mem d (keys M K e p)) :
    (model M).full Q (side M K e L p d) ∧
    M.sub (cart M (side M K e L p d) (tags M K e p d)) A := by
  obtain ⟨ha,he,_⟩ := first_spec r.ord (keyDef M e p) hd
  refine ⟨r.fullRow ha,?_⟩
  intro z hz
  obtain ⟨y,b,rfl,hy,hb⟩ := (cart_spec (M:=M) _ _ _).mp hz
  obtain ⟨x,hx,rfl⟩ := (img_mem L (hDef e (V.root _) (V.const (chosen M K e p d))) y).mp hy
  obtain ⟨_,a,ka,u,rfl⟩ := (tags_mem _ _ _ _ _).mp hb
  have k : H M e x (chosen M K e p d) = H M e x a :=
    (r.equal hx ha ka).mpr (he.trans u.symm)
  rw [k,← r.sameTag hx ka]
  exact (r.pair hx ka).2.2.1

theorem certificate :
    into M K (cart M (keys M K e p) (allTags M K e p)) := by
  obtain ⟨g,h,_⟩ := formEmb (M:=M) (X:=K) (Y:=cart M (keys M K e p) (allTags M K e p))
    ((keyDef M e p).ord (tDef e (V.const p) (V.root _))) (by
      intro a ha
      exact (cart_spec (M:=M) _ _ _).mpr ⟨_,_,rfl,(img_mem K (keyDef M e p) _).mpr ⟨a,ha,rfl⟩,
        (img_mem K (tDef e (V.const p) (V.root _)) _).mpr ⟨a,ha,rfl⟩⟩)
    (fun _ _ ha hb eq => r.disjoint ha hb (op_inj (M:=M) eq).1 (op_inj (M:=M) eq).2)
  exact ⟨g,h⟩

end Rows
end IU633FO
