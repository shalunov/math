import IU845Nat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
namespace IU845.N
universe u
noncomputable section
variable {M : Type u} [L.Structure M] {b : Base M} {x y : N b}

instance : LT (N b) := ⟨fun a c => a.val ∈ₘ c.val⟩
instance : LE (N b) := ⟨fun a c => a = c ∨ a < c⟩
theorem tri (x y : N b) : x = y ∨ x < y ∨ y < x :=
  (b.Z.compareNat b.hw _ x.mem _ y.mem).imp_left N.ext
theorem cycle (h : x < y) (e : y < x) : False := b.Z.noCycle h e
theorem ir (x : N b) : ¬ x < x := b.Z.irrefl x.val
instance : LinearOrder (N b) where
  le_refl _ := .inl rfl
  le_trans := by
    rintro i j k (rfl|h) (rfl|e)
    · exact .inl rfl
    · exact .inr e
    · exact .inr h
    · exact .inr (b.Z.natTrans b.hw _ k.mem _ e _ h)
  le_antisymm := by
    rintro i j (e|h) (e'|h')
    · exact e
    · exact e
    · exact e'.symm
    · exact (cycle h h').elim
  le_total i j := (tri i j).elim (fun e => .inl (.inl e))
    (fun p => p.elim (fun h => .inl (.inr h)) (fun h => .inr (.inr h)))
  lt_iff_le_not_ge := by
    intro i j
    refine ⟨fun h => ⟨.inr h,?_⟩,fun h => h.1.resolve_left fun e => h.2 (.inl e.symm)⟩
    rintro (rfl|g)
    · exact ir _ h
    · exact cycle h g
  toDecidableLE := Classical.decRel _
theorem mem_lt (x y : N b) : x.val ∈ₘ y.val ↔ x < y := Iff.rfl
theorem nn (x : N b) : 0 ≤ x := (b.Z.zero_le b.hw zero _ x.mem).imp_left N.ext
theorem ls (x : N b) : x < x.suc := (x.succ _).mpr (.inr rfl)
theorem lt_s (x y : N b) : x < y.suc ↔ x ≤ y := by
  change x.val ∈ₘ y.suc.val ↔ x = y ∨ x < y
  rw [y.succ x.val,or_comm,N.ext_iff]
  rfl
theorem sl (h : x < y) : x.suc ≤ y :=
  (b.Z.succ_le b.hw x.succ _ y.mem h).imp_left N.ext
theorem pred (x : N b) : x = 0 ∨ ∃ n : N b, x = n.suc := by
  rcases b.Z.prev b.hw _ x.mem with e|⟨t,h,s⟩
  · exact .inl (N.ext (b.Z.emptyEq e zero))
  · exact .inr ⟨⟨t,h⟩,N.ext (b.Z.succEq s (succ ⟨t,h⟩))⟩

theorem existsAdd (x : N b) : ∀ y, x ≤ y → ∃ d, y = x + d := by
  let Q (y : M) := x.val ∈ₘ y ∨ x.val = y → ∃ d, d ∈ₘ b.w ∧ Add b.w x.val d y
  apply ind (fun y => x ≤ y → ∃ d, y = x+d) Q
  · unfold Q
    apply dImp
    · by_formula
    apply dEx
    apply dAnd
    · by_formula
    exact dAdd (atomParam _) (atomParam _) (atomVar (Sum.inr 0 : Fin 1 ⊕ Fin 1))
      (atomVar (Sum.inl 0))
  · intro y
    have h : x.val ∈ₘ y.val ∨ x.val = y.val ↔ x ≤ y := by
      rw [or_comm,← N.ext_iff]; rfl
    unfold Q
    rw [h]
    apply imp_congr_right
    intro _
    constructor
    · rintro ⟨d,h,e⟩
      exact ⟨⟨d,h⟩,N.ext (e.unique b.Z b.hw (plus _ _))⟩
    · rintro ⟨d,rfl⟩
      exact ⟨_,d.mem,plus x d⟩
  · intro h
    exact ⟨0,by rw [az,le_antisymm h (nn x)]⟩
  · intro n ih h
    rcases h.eq_or_lt with e|l
    · exact ⟨0,e.symm.trans (az x).symm⟩
    obtain ⟨d,hd⟩ := ih ((lt_s _ _).mp l)
    exact ⟨d.suc,by rw [asu,← hd]⟩

theorem leAdd (x : N b) : ∀ y, x ≤ x+y := by
  apply ind (fun y => x ≤ x+y) (fun t => ∃ z, Add b.w x.val t z ∧ (x.val = z ∨ x.val ∈ₘ z))
  · apply dEx
    apply dAnd
    · exact dAdd (atomParam _) (atomParam _) (atomVar (Sum.inl 0 : Fin 1 ⊕ Fin 1))
        (atomVar (Sum.inr 0))
    · by_formula
  · intro y
    constructor
    · rintro ⟨z,h,e⟩
      rw [h.unique b.Z b.hw (plus x y)] at e
      exact e.imp_left N.ext
    · exact fun e => ⟨_,plus x y,(show x = x+y ∨ x < x+y from e).imp_left (congrArg val)⟩
  · rw [az]
  · intro y ih
    rw [asu]
    exact le_trans ih (ls _).le

theorem ltAdd (h : 0 < y) (x : N b) : x < x+y := by
  rcases pred y with rfl|⟨n,rfl⟩
  · exact (ir _ h).elim
  rw [asu]
  exact (lt_s _ _).mpr (leAdd _ _)
theorem addLt (h : x < y) (a : N b) : a + x < a + y := by
  obtain ⟨d,e⟩ := existsAdd x y h.le
  have p : 0 < d := (nn d).lt_of_ne fun t => h.ne (by rw [e,← t,az])
  rw [e,← aa]
  exact ltAdd p _

instance : ExistsAddOfLE (N b) := ⟨fun h => existsAdd _ _ h⟩
instance : IsOrderedCancelAddMonoid (N b) where
  add_le_add_left a c h d := by
    rw [add_comm a d,add_comm c d]
    exact (show StrictMono (fun a : N b => d + a) from fun _ _ h => addLt h d).monotone h
  le_of_add_le_add_left _ _ _ h := le_of_not_gt (fun l => (addLt l _).not_ge h)

theorem posMul (h : 0 < x) (e : 0 < y) : 0 < x*y := by
  rcases pred y with rfl|⟨n,rfl⟩
  · exact (ir _ e).elim
  rw [msu,ac]
  exact lt_of_lt_of_le h (leAdd x _)
theorem mulLt (h : x < y) {a : N b} (p : 0 < a) : a*x < a*y := by
  obtain ⟨d,e⟩ := existsAdd x y h.le
  have pd : 0 < d := (nn d).lt_of_ne fun t => h.ne (by rw [e,← t,az])
  rw [e,distrib]
  exact ltAdd (posMul p pd) _
instance : IsStrictOrderedRing (N b) where
  zero_le_one := nn _
  exists_pair_ne := ⟨0,1,(ls 0).ne⟩
  mul_lt_mul_of_pos_left _ p _ _ h := mulLt h p
  mul_lt_mul_of_pos_right a p _ _ h := by rw [mul_comm _ a,mul_comm _ a]; exact mulLt h p
end
end IU845.N
