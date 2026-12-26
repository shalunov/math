import PairAdapter1634

/-! Functions in a Boolean universe are represented by sets of ordered
pairs. Arbitrary well-founded names for such sets may be functional on
only a part of the algebra. Reading a function uses all possible real
outputs there, without choosing an external representative of a generic. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Finish
open EastonBV EastonBV.Name IU1634.Borel FaceRead
open IU1633.Names
variable {B : Type} [CompleteBooleanAlgebra B] {n : ℕ} {p q : B}

abbrev Args (B : Type) (n : ℕ) := Fin n → RealName B

def cell (x : Args B n) (y : RealName B) : Name B :=
  namedPair (tuple x) (real y)

def box (B : Type) [CompleteBooleanAlgebra B] (n : ℕ) : Name B :=
  .sup (Args B n × RealName B) (fun t => cell t.1 t.2) (fun _ => ⊤)

def edge (G : Name B) (x : Args B n) (y : RealName B) : B := mem (cell x y) G

structure FunctionAt (p : B) (n : ℕ) (G : Name B) : Prop where
  typed : p ≤ sub G (box B n)
  total : ∀ x : Args B n, p ≤ ⨆ y, edge G x y
  single : ∀ (x : Args B n) (y z : RealName B) (q : B), q ≤ p →
    q ≤ edge G x y → q ≤ edge G x z → q ≤ equal y z

theorem agree_iff {x y : RealName B} : IU1633.Agree p x y ↔ p ≤ equal x y := by
  refine ⟨fun h => le_iInf fun n => ?_,fun h n => local_same (h.trans (iInf_le _ n))⟩
  exact le_inf (le_himp_iff.mpr ((h n).le.trans inf_le_right))
    (le_himp_iff.mpr ((h n).ge.trans inf_le_right))

theorem cells {x u : Args B n} {y v : RealName B} :
    p ≤ beq (cell x y) (cell u v) ↔
      (∀ i, p ≤ equal (x i) (u i)) ∧ p ≤ equal y v := by
  simp only [cell,pair_eq,le_inf_iff,tuple_eq,real_eq,agree_iff]

theorem move_edge {G : Name B} {x u : Args B n} {y v : RealName B}
    (h : p ≤ edge G x y) (hx : ∀ i, p ≤ equal (x i) (u i)) (hy : p ≤ equal y v) :
    p ≤ edge G u v :=
  (le_inf (cells.mpr ⟨hx,hy⟩) h).trans (mem_congr_item _ _ _)

def encode (D : MapN B n) : Name B :=
  .sup (Args B n) (fun x => cell x (D x)) (fun _ => ⊤)

theorem present (D : MapN B n) (x : Args B n) : p ≤ edge (encode D) x (D x) :=
  le_top.trans (entry_mem (encode D) x)

theorem value {D : MapN B n} (hd : Local p D) (hq : q ≤ p)
    {x : Args B n} {y : RealName B} :
    q ≤ edge (encode D) x y ↔ q ≤ equal y (D x) := by
  refine ⟨fun h => ?_,fun h => move_edge (present D x) (fun _ => eq_refl _) (eq_rev h)⟩
  change q ≤ ⨆ u, ⊤ ⊓ beq (cell x y) (cell u (D u)) at h
  refine (le_inf hq h).trans ?_
  rw [inf_iSup_eq]
  refine iSup_le fun u => ?_
  have k := cells.mp (show p ⊓ (⊤ ⊓ beq (cell x y) (cell u (D u))) ≤
    beq (cell x y) (cell u (D u)) from inf_le_right.trans inf_le_right)
  exact eq_trans k.2 (eq_rev (hd x u _ inf_le_left k.1))

theorem encoded {D : MapN B n} (hd : Local p D) : FunctionAt p n (encode D) := by
  refine ⟨?_,fun x => le_iSup_of_le (D x) (present D x),fun x y z b hb hy hz =>
    eq_trans ((value hd hb).mp hy) (eq_rev ((value hd hb).mp hz))⟩
  change p ≤ ⨅ x, (⊤ : B) ⇨ mem (cell x (D x)) (box B n)
  exact le_iInf fun x => le_himp_iff.mpr (le_top.trans (entry_mem (box B n) (x,D x)))

def decode (n : ℕ) (G : Name B) : MapN B n :=
  fun x k => ⨆ y, edge G x y ⊓ y k

variable {G : Name B}

theorem read_edge (h : FunctionAt p n G) (hq : q ≤ p)
    {x : Args B n} {y : RealName B} (hy : q ≤ edge G x y) :
    q ≤ equal (decode n G x) y := by
  refine agree_iff.mp fun k => le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
  · unfold decode
    rw [inf_iSup_eq]
    refine iSup_le fun z => ?_
    have e := agree_iff.mpr (h.single x z y (q ⊓ (edge G x z ⊓ z k))
      (inf_le_left.trans hq) (inf_le_right.trans inf_le_left) (inf_le_left.trans hy))
    exact (le_inf le_rfl (inf_le_right.trans inf_le_right)).trans ((e k).le.trans inf_le_right)
  · exact le_iSup_of_le y (inf_le_inf_right _ hy)

theorem decoded_at (h : FunctionAt p n G) (x : Args B n) :
    p ≤ edge G x (decode n G x) := by
  refine (le_inf le_rfl (h.total x)).trans ?_
  rw [inf_iSup_eq]
  exact iSup_le fun y => move_edge (y := y) inf_le_right (fun _ => eq_refl _)
    (eq_rev (read_edge h inf_le_left inf_le_right))

theorem decoded (h : FunctionAt p n G) : Local p (decode n G) :=
  fun x y _ hq he => h.single y _ _ _ hq
    (move_edge (hq.trans (decoded_at h x)) he (eq_refl _)) (hq.trans (decoded_at h y))

/-- The entire graph agrees as a set, including its domain and range. -/
theorem round_trip (h : FunctionAt p n G) : p ≤ beq G (encode (decode n G)) := by
  refine ext_le (fun w => ?_) (fun w => ?_)
  · let b := p ⊓ mem w G
    have hk : b ≤ ⨆ t : Args B n × RealName B, ⊤ ⊓ beq w (cell t.1 t.2) :=
      mem_congr_set h.typed
    refine (le_inf (le_refl b) hk).trans ?_
    rw [inf_iSup_eq]
    refine iSup_le fun t => ?_
    let a := b ⊓ (⊤ ⊓ beq w (cell t.1 t.2))
    have he : a ≤ beq w (cell t.1 t.2) := inf_le_right.trans inf_le_right
    have hv : a ≤ edge G t.1 t.2 :=
      (le_inf he (inf_le_left.trans inf_le_right)).trans (mem_congr_item _ _ _)
    have hb : a ≤ p := inf_le_left.trans inf_le_left
    have hm := (value (decoded h) hb (x := t.1) (y := t.2)).mpr
      (eq_rev (read_edge h hb hv))
    exact (le_inf (he.trans_eq (beq_symm _ _)) hm).trans (mem_congr_item _ _ _)
  · have hs : p ≤ sub (encode (decode n G)) G := by
      change p ≤ ⨅ x, (⊤ : B) ⇨ edge G x (decode n G x)
      simpa only [top_himp,le_iInf_iff] using decoded_at h
    exact mem_congr_set hs

end IU1634.Finish
