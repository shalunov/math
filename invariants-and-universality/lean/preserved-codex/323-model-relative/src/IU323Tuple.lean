import CanonicalEquivalences
import IU323Few
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
variable {I : Type} [Finite I] {n : Nat}

def allList (I : Type) [Finite I] := (Finite.exists_univ_list I).choose
theorem allMem (i : I) : i ∈ allList I := (Finite.exists_univ_list I).choose_spec.2 i
theorem dAll {p : I → Γ → Prop} (d : ∀ i, D A (p i)) :
    D A (fun x => ∀ i, p i x) := by
  have sub (L : List I) : D A (fun x => ∀ i ∈ L, p i x) := by
    induction L with
    | nil => exact (D.no _).neg.congr fun x => by simp
    | cons i L ih => exact ((d i).and ih).congr fun x => by simp
  exact (sub (allList I)).congr fun _ => ⟨fun h i => h i (allMem i),fun h i _ => h i⟩

theorem fewUnion {P : I → M.obj → Prop} (h : ∀ i, Few M (P i)) :
    Few M (fun x => ∃ i, P i x) := by
  have sub (L : List I) : Few M (fun x => ∃ i ∈ L, P i x) := by
    induction L with
    | nil => exact (fewOne M.empty).mono (by simp)
    | cons i L ih =>
      apply ((h i).or ih).mono
      rintro x ⟨j,hj,k⟩
      rcases List.mem_cons.mp hj with rfl|w
      · exact .inl k
      · exact .inr ⟨_,w,k⟩
  exact (sub (allList I)).mono fun _ ⟨i,hi⟩ => ⟨_,allMem i,hi⟩

def gather (M : Model.{u}) (s : I → M.obj) : List I → M.obj
  | [] => M.empty
  | i::L => un M (M.pair (s i) (s i)) (gather M s L)
def ran (M : Model.{u}) (s : I → M.obj) := gather M s (allList I)
theorem memRan {s : I → M.obj} : M.mem a (ran M s) ↔ ∃ i, s i = a := by
  have h (L : List I) : M.mem a (gather M s L) ↔ ∃ i ∈ L, s i = a := by
    induction L with
    | nil => simp [gather,M.empty_spec]
    | cons i L ih => simp [gather,memUn,M.pair_spec,ih,eq_comm]
  exact (h _).trans ⟨fun ⟨i,_,hi⟩ => ⟨i,hi⟩,fun ⟨i,hi⟩ => ⟨i,allMem i,hi⟩⟩
theorem vran {s : I → Γ → M.obj} (h : ∀ i, V A (s i)) :
    V A (fun x => ran M (fun i => s i x)) := by
  unfold ran
  induction allList I with
  | nil => exact V.const _
  | cons i L ih => exact (((h i).pair (h i)).pair ih).su

theorem fewRan {P : I → M.obj → Prop} (h : ∀ i, Few M (P i)) :
    Few M (fun z => ∃ s, (∀ i, P i (s i)) ∧ ran M s = z) := by
  unfold ran
  induction allList I with
  | nil => exact (fewOne M.empty).mono fun _ ⟨_,_,e⟩ => e.symm
  | cons i L ih =>
    apply Few.combine (F:=fun x y => un M (M.pair x x) y)
      (fun d e => ((d.pair d).pair e).su) (h i) ih
    exact fun _ ⟨s,k,e⟩ => ⟨s i,_,k i,⟨s,k,rfl⟩,e⟩

def support (M : Model.{u}) (s : I → M.obj) := M.sUnion (ran M s)
theorem inSupport {s : I → M.obj} : M.mem a (support M s) ↔ ∃ i, M.mem a (s i) := by
  rw [support,M.union_spec]
  exact ⟨fun ⟨_,h,k⟩ => by obtain ⟨i,rfl⟩ := memRan.mp h; exact ⟨i,k⟩,
    fun ⟨i,h⟩ => ⟨_,memRan.mpr ⟨i,rfl⟩,h⟩⟩

theorem smSupport {s : I → M.obj} (h : ∀ i, Small M (s i)) : Small M (support M s) := by
  have w (L : List I) : Small M (M.sUnion (gather M s L)) := by
    induction L with
    | nil =>
      have bad (x : M.obj) (hx : M.mem x (M.sUnion M.empty)) : False := by
        obtain ⟨_,e,_⟩ := (M.union_spec _ _).mp hx
        exact M.empty_spec _ e
      exact ⟨fun x hx => (bad x hx).elim,⟨M.empty,fun x hx => (bad x hx).elim⟩⟩
    | cons i L ih =>
      have e : M.sUnion (gather M s (i::L)) = un M (s i) (M.sUnion (gather M s L)) := by
        apply M.ext; intro x
        rw [M.union_spec,memUn,M.union_spec]
        constructor
        · rintro ⟨y,hy,k⟩
          rcases memUn.mp hy with t|t
          · rcases (M.pair_spec _ _ _).mp t with rfl|rfl <;> exact .inl k
          · exact .inr ⟨_,t,k⟩
        · rintro (k|⟨y,hy,k⟩)
          · exact ⟨_,memUn.mpr (.inl ((M.pair_spec _ _ _).mpr (.inl rfl))),k⟩
          · exact ⟨_,memUn.mpr (.inr hy),k⟩
      rw [e]; exact (h i).un ih
  exact w _

def idx (M : Model.{u}) : Nat → N M
  | 0 => 0
  | k+1 => S (idx M k)
theorem idxInj (M : Model.{u}) : Function.Injective (idx M) := by
  intro i
  induction i with
  | zero =>
    intro j e; cases j with
    | zero => rfl
    | succ j => exact (sn _ e.symm).elim
  | succ i ih =>
    intro j e; cases j with
    | zero => exact (sn _ e).elim
    | succ j => exact congrArg Nat.succ (ih (injS e))

def tag (M : Model.{u}) (i : Fin n) := (idx M i.val).v
theorem tagInj {i j : Fin n} (e : tag M i = tag M j) : i = j :=
  Fin.ext (idxInj M (N.ext e))

def elem (M : Model.{u}) (ordered : Bool) (i : Fin n) (x : M.obj) :=
  if ordered then M.ordered (tag M i) x else x
def pack (M : Model.{u}) (ordered : Bool) (s : Fin n → M.obj) :=
  ran M fun i => elem M ordered i (s i)
theorem vpack (o : Bool) {s : Fin n → Γ → M.obj} (h : ∀ i, V A (s i)) :
    V A (fun x => pack M o fun i => s i x) := by
  unfold pack; apply vran
  intro i; cases o
  · exact h i
  · exact (V.const _).ord (h i)

theorem fewPack (o : Bool) {P : Fin n → M.obj → Prop} (h : ∀ i, Few M (P i)) :
    Few M (fun z => ∃ s, (∀ i, P i (s i)) ∧ pack M o s = z) := by
  have d (i : Fin n) : Few M (fun x => ∃ y, P i y ∧ elem M o i y = x) := by
    apply Few.image (F:=elem M o i) _ (h i) (fun _ e => e)
    intro Δ B f hf
    cases o
    · exact hf
    · exact (V.const _).ord hf
  exact (fewRan d).mono fun _ ⟨s,hs,e⟩ => ⟨_,fun i => ⟨_,hs i,rfl⟩,e⟩

theorem readPack (s : Fin n → M.obj) (i : Fin n) :
    read M (pack M true s) (tag M i) = s i := by
  apply pick_spec (p:=M.atPair (pack M true s) (tag M i)) (memRan.mpr ⟨i,rfl⟩)
  intro z hz
  obtain ⟨j,k⟩ := memRan.mp hz
  obtain ⟨e,t⟩ := op_inj (M:=M) (a:=tag M j) (b:=s j) k
  rw [tagInj e] at t
  exact t.symm
theorem packEq {o : Bool} {s t : Fin n → M.obj} (e : pack M o s = pack M o t)
    (i : Fin n) : ∃ j, s i = t j := by
  cases o
  · have h : M.mem (s i) (pack M false s) := memRan.mpr ⟨i,rfl⟩
    rw [e] at h
    obtain ⟨j,k⟩ := memRan.mp h
    exact ⟨j,k.symm⟩
  · exact ⟨i,by rw [← readPack s i,e,readPack]⟩

end IU323
