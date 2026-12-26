import Fibre843
open IU823FO IU16410 Classical
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2000000
set_option maxRecDepth 3400

/-! Row n has a single separator at position h(n).
At indices cp n j < cp n (h n) in that row every bit is zero. -/
def Row (M : Model.{u}) (b : M.obj) (n j : N M) := M.mem (cp n j).v b
def decode (M : Model.{u}) (b : M.obj) (n : N M) : N M := pick 0 (Row M b n)
def Good (M : Model.{u}) (b : M.obj) :=
  M.sub b M.omega ∧ ∀ n k : N M, Row M b n k ↔ k = decode M b n

theorem decode_inside (M : Model.{u}) (b : M.obj) : Inside (decode M b) := by
  apply graph_exists
  unfold decode
  apply Num.pick
  unfold Row
  fd

theorem code {h : Fn M} (hh : Inside h) :
    ∃ b, Good M b ∧ decode M b = h := by
  obtain ⟨s,hs⟩ := hh
  obtain ⟨b,hb⟩ := sep M.omega (p:=fun x => ∃ i : N M, x = (cp i (val M s i)).v) (by fd)
  have row (n j : N M) : Row M b n j ↔ j = h n := by
    rw [Row,hb,and_iff_right (N.ok _)]
    constructor
    · rintro ⟨i,e⟩
      obtain ⟨rfl,d⟩ := cp_inj (N.ext e)
      exact d.trans (hs.val_eq _)
    · rintro rfl
      exact ⟨n,by rw [hs.val_eq]⟩
  have he : decode M b = h := by
    funext n
    exact pick_spec (p:=Row M b n) ((row n _).mpr rfl) (fun j => (row n j).mp)
  refine ⟨b,⟨fun x hx => ((hb x).mp hx).1,?_⟩,he⟩
  rw [he]
  exact row

theorem first_mark {b : M.obj} (hb : Good M b) (n k : N M) :
    k < decode M b n ↔ ∀ j : N M, j ≤ k → ¬ M.mem (cp n j).v b := by
  constructor
  · intro h j hj e
    exact ne_of_lt (llt hj h) ((hb.2 n j).mp e)
  · intro h
    exact (split_lt _ _).resolve_right (fun he => h _ he ((hb.2 n _).mpr rfl))

def Answer (M : Model.{u}) (q A g s r b : M.obj) :=
  Good M b ∧ AtClass M q A g (read M q (read M s r)) (decode M b)

theorem answerDef {Γ : Type u} {B : Ctx M Γ} {r b : Γ → M.obj}
    (q A g s : M.obj) (hr : V B r) (hb : V B b) :
    D B (fun a => Answer M q A g s (r a) (b a)) := by
  unfold Answer Good AtClass digits Bdd Sets.sub Sets.atPair decode Row
  repeat' first | with_reducible apply Num.pick | fo2

def C (M : Model.{u}) := M.power M.omega

theorem pairSpace {X Y x y : M.obj} (hx : M.mem x X) (hy : M.mem y Y) :
    M.mem (M.ordered x y) (M.power (M.power (M.sUnion (M.pair X Y)))) := by
  have u : M.mem x (M.sUnion (M.pair X Y)) :=
    (M.union_spec _ _).mpr ⟨X,(M.pair_spec _ _ _).mpr (.inl rfl),hx⟩
  have v : M.mem y (M.sUnion (M.pair X Y)) :=
    (M.union_spec _ _).mpr ⟨Y,(M.pair_spec _ _ _).mpr (.inr rfl),hy⟩
  apply (M.power_spec _ _).mpr
  intro t ht
  apply (M.power_spec _ _).mpr
  intro z hz
  rcases (M.pair_spec _ _ _).mp ht with rfl|rfl
  · rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;> exact u
  · rcases (M.pair_spec _ _ _).mp hz with rfl|rfl
    · exact u
    · exact v

def IsRelation (M : Model.{u}) (R X Y : M.obj) (P : M.obj → M.obj → Prop) :=
  ∀ z, M.mem z R ↔ ∃ x y, M.mem x X ∧ M.mem y Y ∧ z = M.ordered x y ∧ P x y

theorem relation_exists (X Y : M.obj) (P : M.obj → M.obj → Prop)
    (df : D (base M).up.up (fun a => P a.1.2 a.2)) :
    ∃ R, IsRelation M R X Y P := by
  let space := M.power (M.power (M.sUnion (M.pair X Y)))
  let W := fun z => ∃ x y, M.mem x X ∧ M.mem y Y ∧ z = M.ordered x y ∧ P x y
  have dw : D (base M) W := by
    unfold W
    apply D.ex
    apply D.ex
    apply D.and
    · fd
    apply D.and
    · fd
    apply D.and
    · fd
    exact df
  obtain ⟨R,hR⟩ := sep space dw
  refine ⟨R,fun z => (hR z).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨x,y,hx,hy,rfl,_⟩ := h
  exact pairSpace hx hy

theorem IsRelation.edge {R X Y x y : M.obj} {P : M.obj → M.obj → Prop}
    (h : IsRelation M R X Y P) :
    M.atPair R x y ↔ M.mem x X ∧ M.mem y Y ∧ P x y := by
  constructor
  · intro e
    obtain ⟨a,b,ha,hb,eq,hp⟩ := (h _).mp e
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
    exact ⟨ha,hb,hp⟩
  · exact fun ⟨hx,hy,hp⟩ => (h _).mpr ⟨x,y,hx,hy,rfl,hp⟩

/-- The only input about s used here is that it is an internal tape-to-tape map. -/
theorem total_bound_relation {Y q s : M.obj} (hq : Maps M (C M) Y q)
    (hc : CountableOnto M Y q) (hs : Maps M (C M) (C M) s) (A g : M.obj) :
    ∃ R, IsRelation M R (C M) (C M) (Answer M q A g s) ∧
      ∀ r, M.mem r (C M) → ∃ b, M.atPair R r b := by
  obtain ⟨R,hR⟩ := relation_exists (C M) (C M) (Answer M q A g s)
    (answerDef q A g s (V.last _).up (V.last _))
  refine ⟨R,hR,?_⟩
  intro r hr
  obtain ⟨e,he⟩ := (hc _ (hq.read_spec (hs.read_spec hr).1).1).2
  obtain ⟨h,ih,bh⟩ := one_fibre he A g
  obtain ⟨b,hb,eq⟩ := code ih
  refine ⟨b,hR.edge.mpr ⟨hr,(M.power_spec _ _).mpr hb.1,hb,?_⟩⟩
  rw [eq]
  exact bh
end IU843FO
