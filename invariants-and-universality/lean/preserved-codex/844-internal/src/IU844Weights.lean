import IU844Binary
/-! A row receives one token for each subset of the coordinates on
which it covers the point played. Its weight doubles at a covered move. -/
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k r : Num A} {w n R Y U V W p a s y t x z : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7800

def HitSubset (n p a s : M) : Prop := ∀ i, i ∈ᵐ s → i ∈ᵐ n ∧ ∃ y, App p i y ∧ y ∈ᵐ a
def Tokens (R n p U : M) : Prop :=
  ∀ t, t ∈ᵐ U ↔ ∃ a s, a ∈ᵐ R ∧ HitSubset n p a s ∧ Ordered a s t

def RowOf (t a : M) : Prop := ∃ s, Ordered a s t
def MissToken (y t : M) : Prop := ∃ a, RowOf t a ∧ ¬ y ∈ᵐ a

theorem FO.hitSubset {α : Type} {n p a s : (α → M) → M}
    (hn : TermD n) (hp : TermD p) (ha : TermD a) (hs : TermD s) :
    PredD (fun v => HitSubset (n v) (p v) (a v) (s v)) := by
  unfold HitSubset
  inside

theorem FO.tokens (R : M) : Internal₃ (Tokens R) := by
  intro α n p U hn hp hu
  unfold Tokens
  repeat' first | apply FO.hitSubset | in_step

theorem FO.rowOf : Internal₂ (RowOf (M := M)) := by
  intro α t a ht ha
  unfold RowOf
  inside

theorem FO.missToken : Internal₂ (MissToken (M := M)) := by
  intro α y t hy ht
  unfold MissToken
  repeat' first | apply FO.rowOf | in_step

theorem RowOf.unique {b : M} (h : RowOf t a) (q : RowOf t b) : a = b := by
  obtain ⟨_,p⟩ := h
  obtain ⟨_,p'⟩ := q
  exact (p.inj p').1

theorem Tokens.row (u : Tokens R n p U) (tu : t ∈ᵐ U) :
    ∃! a, a ∈ᵐ R ∧ RowOf t a := by
  obtain ⟨a,s,ar,_,o⟩ := (u t).1 tu
  exact ⟨a,⟨ar,s,o⟩,fun _ h => h.2.unique ⟨s,o⟩⟩

theorem Tokens.projection (u : Tokens R n p U) (zf : ZF M) {f : M} (mf : Maps f W U) :
    ∃ g, Maps g W R ∧ ∀ x t a, App f x t → App g x a → RowOf t a := by
  let B := fun x a => ∃ t, App f x t ∧ a ∈ᵐ R ∧ RowOf t a
  have d : Internal₂ B := by
    intro α x a hx ha
    unfold B
    repeat' first | apply FO.rowOf | in_step
  have tt : ∀ x, x ∈ᵐ W → ∃! a, B x a := by
    intro x xw
    obtain ⟨t,xt⟩ := mf.1.total xw
    obtain ⟨a,h,un⟩ := u.row (mf.2 x t xw xt)
    refine ⟨a,⟨t,xt,h⟩,?_⟩
    rintro b ⟨t',xt',k⟩
    obtain rfl := mf.1.unique xt xt'
    exact un b k
  obtain ⟨g,gg,rep⟩ := zf.graphOf B W d tt
  refine ⟨g,⟨gg,?_⟩,?_⟩
  · intro x a _ h
    obtain ⟨_,_,_,ar,_⟩ := (rep _ _).1 h
    exact ar
  · intro x t a xt xa
    obtain ⟨_,t',xt',_,o⟩ := (rep _ _).1 xa
    obtain rfl := mf.1.unique xt xt'
    exact o

theorem Size.tokens (sr : Size R r) (i : Num A) (p : M) :
    ∃ U, Tokens R i.val p U ∧ ∃ j : Num A, Size U j := by
  obtain ⟨P,hp⟩ := A.zf.power i.val
  obtain ⟨Q,hq⟩ := A.zf.product R P
  have sq := sr.product ((Size.self i).power hp) hq
  let T := fun t => ∃ a s, a ∈ᵐ R ∧ HitSubset i.val p a s ∧ Ordered a s t
  have dt : Internal₁ T := by
    intro α t ht
    unfold T
    repeat' first | apply FO.hitSubset | in_step
  obtain ⟨U,hu,k,sk⟩ := sq.restrict dt
  refine ⟨U,fun t => (hu t).trans ⟨And.right,fun h => ⟨(hq t).2 ?_,h⟩⟩,k,sk⟩
  obtain ⟨a,s,ar,hit,o⟩ := h
  exact ⟨a,s,ar,(hp s).2 (fun v hv => (hit v hv).1),o⟩

theorem Tokens.empty (u : Tokens R A.zero p U) (sr : Size R r) : Size U r := by
  obtain ⟨V,e,hv⟩ := A.zf.column R A.zero
  have eq : V = U := by
    refine A.zf.ext V U ?_
    intro t
    rw [hv t,u t]
    constructor
    · rintro ⟨a,ar,o⟩
      exact ⟨a,A.zero,ar,fun i h => absurd h (A.ez i),o⟩
    · rintro ⟨a,s,ar,h,o⟩
      have ez : EmptySet s := fun i hi => A.ez i (h i hi).1
      obtain rfl := A.zf.emptyUnique ez A.ez
      exact ⟨a,ar,o⟩
  exact eq ▸ sr.move e

theorem Tokens.ne (u : Tokens R n p U) (zf : ZF M) (ne : InhabitedSet R) :
    InhabitedSet U := by
  obtain ⟨a,ar⟩ := ne
  obtain ⟨v,ev⟩ := zf.empty
  obtain ⟨t,o⟩ := zf.ordered a v
  exact ⟨t,(u t).2 ⟨a,v,ar,fun i h => absurd h (ev i),o⟩⟩
end IU844
