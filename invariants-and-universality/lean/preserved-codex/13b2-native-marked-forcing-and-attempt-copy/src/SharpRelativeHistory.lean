import OrdinalFacts16410
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- Successor reads the checked operator on the true preceding value.
Zero and limit stages take the true union of the earlier values. -/
def relativeHistoryRule (V : ZFCModel.{0}) (Step : V.obj → V.obj → Prop)
    (a F x : V.obj) : Prop :=
  (∀ b y, V.mem b a → a = V.succ b → V.atPair F b y → Step y x) ∧
  ((¬ ∃ b, V.mem b a ∧ a = V.succ b) →
    ∀ u, V.mem u x ↔ ∃ b y, V.mem b a ∧ V.atPair F b y ∧ V.mem u y)

def relativeHistory (V : ZFCModel.{0}) (Step : V.obj → V.obj → Prop)
    (a F : V.obj) : Prop :=
  ∃ d W, d = V.succ a ∧ V.Map F d W ∧
    ∀ b z, V.atPair F b z → relativeHistoryRule V Step b F z

def relativeLast (V : ZFCModel.{0}) (Step : V.obj → V.obj → Prop)
    (a x : V.obj) : Prop :=
  ∃ F, relativeHistory V Step a F ∧ V.atPair F a x

variable {Step : V.obj → V.obj → Prop}

theorem relative_history_definable
    (stepDef : ∀ i j, V.D (fun s => Step (s i) (s j))) (i j : Nat) :
    V.D (fun s => relativeHistory V Step (s i) (s j)) := by
  unfold relativeHistory relativeHistoryRule
  repeat first
    | exact ⟨.bot, fun _ => Iff.rfl⟩
    | apply D.atom
    | apply D.atPair
    | apply D.graph
    | apply D.succEq
    | apply D.both
    | apply D.iff
    | apply D.neg
    | apply D.imp
    | apply D.some
    | apply D.every
    | apply stepDef

theorem relative_last_definable
    (stepDef : ∀ i j, V.D (fun s => Step (s i) (s j))) (i j : Nat) :
    V.D (fun s => relativeLast V Step (s i) (s j)) := by
  unfold relativeLast
  apply D.some
  exact (relative_history_definable stepDef (i+1) 0).both (D.atPair V 0 (i+1) (j+1))

/-- Two independently assembled internal histories agree on every
common index, with no external ordinals or external Foundation. -/
theorem relative_history_coherent {a b F G : V.obj}
    (oa : V.Ordinal a) (ob : V.Ordinal b)
    (unique : ∀ u x y, Step u x → Step u y → x = y)
    (hf : relativeHistory V Step a F) (hg : relativeHistory V Step b G) :
    ∀ i, V.mem i (V.succ a) → V.mem i (V.succ b) → V.app F i = V.app G i := by
  obtain ⟨_,X,rfl,mf,rf⟩ := hf
  obtain ⟨_,Y,rfl,mg,rg⟩ := hg
  have pre {v n j : V.obj} (o : V.Ordinal v)
      (hn : V.mem n (V.succ v)) (hj : V.mem j n) : V.mem j (V.succ v) := by
    rcases (V.mem_succ _ _).mp hn with h|rfl
    · exact (V.mem_succ _ _).mpr (.inl (o.1 _ h _ hj))
    · exact (V.mem_succ _ _).mpr (.inl hj)
  obtain ⟨B,hB⟩ := V.cut (V.succ a) (push (V.succ b) (push F (V.env G)))
    (fun s => V.mem (s 0) (s 1) ∧ ∃ x y, V.atPair (s 2) (s 0) x ∧
      V.atPair (s 3) (s 0) y ∧ x ≠ y) (by int16410)
  change ∀ i, V.mem i B ↔ V.mem i (V.succ a) ∧ V.mem i (V.succ b) ∧
    (∃ x y, V.atPair F i x ∧ V.atPair G i y ∧ x ≠ y) at hB
  intro i hi hj
  apply Classical.byContradiction
  intro bad
  have z := (hB i).mpr ⟨hi,hj,_,_,(mf.2 i hi).2,(mg.2 i hj).2,bad⟩
  obtain ⟨n,hn,min⟩ := V.laws.foundation B (nonempty_set z)
  obtain ⟨na,nb,x,y,xf,yg,ne⟩ := (hB _).mp hn
  have near (j : V.obj) (h : V.mem j n) : V.app F j = V.app G j := by
    apply Classical.byContradiction
    intro k
    have ha := pre oa na h
    have hb := pre ob nb h
    exact min j h ((hB _).mpr ⟨ha,hb,_,_,(mf.2 j ha).2,(mg.2 j hb).2,k⟩)
  have t := rf n x xf
  have s := rg n y yg
  apply ne
  by_cases isSucc : ∃ j, V.mem j n ∧ n = V.succ j
  · obtain ⟨j,hj,nj⟩ := isSucc
    exact unique _ _ _ (t.1 j _ hj nj (mf.2 j (pre oa na hj)).2)
      ((near j hj).symm ▸ s.1 j _ hj nj (mg.2 j (pre ob nb hj)).2)
  · apply V.laws.ext
    intro u
    rw [t.2 isSucc,s.2 isSucc]
    constructor
    · rintro ⟨j,v,hj,f,uv⟩
      have e := (map_at mf f).symm.trans (near j hj)
      exact ⟨j,_,hj,(mg.2 j (pre ob nb hj)).2,e ▸ uv⟩
    · rintro ⟨j,v,hj,f,uv⟩
      have e := (map_at mg f).symm.trans (near j hj).symm
      exact ⟨j,_,hj,(mf.2 j (pre oa na hj)).2,e ▸ uv⟩

end IU13B2.Dyadic.InternalTree.Loom
