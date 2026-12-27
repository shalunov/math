import KeySyntax824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

def describes (W s S : M.obj) :=
  ∀ t i, key h W t i → M.app S t = M.app s i.val

variable {W s S : M.obj}

/-- Decode every real to a total internal function on finite positions. -/
theorem as_strategy (w : works M W) (rs : real M s) :
    ∃ S, strategy M S ∧ describes h W s S := by
  obtain ⟨H,u⟩ := finite_domain h
  let a := push W (push M.omega (push M.one (push M.two fun _ => s)))
  let q := someQ (both (keyF 4 3 0 5 6 7) (cell 8 0 1))
  let P := fun t y => ∃ i, key h W t i ∧ M.app s i.val = y
  have form : ∀ t, M.mem t H → ∀ y b, q.holds M.mem (push y (push b (push t a))) ↔ P t y := by
    intro t _ y b
    unfold q
    have norm := fun i => key_ok h (push i (push y (push b (push t a)))) 4 3 0 5 6 7 rfl rfl rfl
    simp only [some_ok,both_ok,norm,cell_ok _ h,push]
    constructor
    · rintro ⟨_,⟨i,rfl,g⟩,z⟩
      exact ⟨i,g,(h.cell_app rs i.property y).mp z⟩
    · rintro ⟨i,g,z⟩
      exact ⟨_,⟨i,rfl,g⟩,(h.cell_app rs i.property y).mpr z⟩
  have total : ∀ t, M.mem t H → ∃ y, M.mem y M.two ∧ P t y ∧ ∀ z, P t z → z = y := by
    intro t b
    obtain ⟨i,g⟩ := key_total h w u t b
    refine ⟨_,(rs.2 _ i.property).1,⟨i,g,rfl⟩,?_⟩
    rintro z ⟨j,e,rfl⟩
    rw [key_single h e g]
  obtain ⟨S,m,v⟩ := h.tabulate P q a form total
  refine ⟨S,⟨H,u,m⟩,?_⟩
  intro t i g
  have b : M.mem t H := (u t).mpr (by obtain ⟨n,k,d,_⟩ := g; exact ⟨n,d⟩)
  obtain ⟨j,c,e⟩ := v t b
  rw [← e,key_single h c g]

/-- Every internal strategy, for either side, is representable by one real. -/
theorem as_real (W : M.obj) (side : Bool) (m : strategy M S) :
    ∃ s, real M s ∧ (onBit M s (zero h) ↔ side = true) ∧ describes h W s S := by
  obtain ⟨H,u,g⟩ := m
  let b := if side then M.one else M.empty
  have e : b = M.one ↔ side = true := by cases side <;> simp [b,h.zero_ne_one]
  let a := push W (push M.omega (push M.one (push M.two (push S (push b fun _ => M.empty)))))
  let q := either (both (.eq 0 7) (.eq 6 3)) (someQ (both (keyF 2 0 1 3 4 5) (cell 6 0 4)))
  obtain ⟨s,rs,c⟩ := h.characteristic q a
  have v : ∀ i : O M, onBit M s i ↔
      (i = zero h ∧ side = true) ∨ ∃ t, key h W t i ∧ M.app S t = M.one := by
    intro i
    unfold onBit
    rw [c _ i.property]
    have norm := fun t => key_ok h (push t (push i.val a)) 2 0 1 3 4 5 rfl rfl rfl
    simp only [q,either_ok,both_ok,eq_ok,some_ok,norm,cell_ok _ h,push]
    change ((i.val = M.empty ∧ b = M.one) ∨ _) ↔ _
    rw [e]
    refine or_congr (and_congr ⟨fun l => Subtype.ext l,congrArg Subtype.val⟩ Iff.rfl) ?_
    constructor
    · rintro ⟨t,⟨j,l,p⟩,d⟩
      obtain rfl := (Subtype.ext l : i = j)
      exact ⟨t,p,(h.fmap g d).2⟩
    · rintro ⟨t,p,d⟩
      have b' : M.mem t H := (u t).mpr (by obtain ⟨n,k,mt,_⟩ := p; exact ⟨n,mt⟩)
      exact ⟨t,⟨i,rfl,p⟩,(h.cell_app g b' _).mpr d⟩
  refine ⟨s,rs,?_,?_⟩
  · rw [v]
    constructor
    · rintro (⟨_,r⟩|⟨_,⟨n,k,_,_,l⟩,_⟩)
      · exact r
      · exact False.elim (nonzero h n k l.symm)
    · exact fun r => .inl ⟨rfl,r⟩
  · intro t i p
    have b' : M.mem t H := (u t).mpr (by obtain ⟨n,k,mt,_⟩ := p; exact ⟨n,mt⟩)
    apply h.bit_present (g.2 _ b').1 (rs.2 _ i.property).1
    refine Iff.trans ?_ (v i).symm
    constructor
    · exact fun d => .inr ⟨_,p,d⟩
    · rintro (⟨rfl,_⟩|⟨l,k,d⟩)
      · obtain ⟨n,k,_,_,l⟩ := p
        exact False.elim (nonzero h n k l.symm)
      · rw [key_injective h p k]
        exact d
end Brief824.Game
