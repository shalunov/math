import ExactHandoff
import IU1772ResolveSuccessor

/-! Infinite initials have no greatest member, proved with the shift graph in the ground. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y n t I U F R : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}}


theorem ordinary_step (α : Ordinal.{u}) : Step (ord α) (ord (succ α)) := by
  refine ⟨order_code.mpr (lt_succ _),?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := element hx
    exact order_code.mpr (hy.trans (lt_succ _))
  intro x hx
  obtain ⟨y,hy,rfl⟩ := element hx
  exact (lt_succ_iff.mp hy).lt_or_eq.imp order_code.mpr (congrArg ord)

theorem small_discrete (k : ℕ) : Discrete (ord (k : Ordinal.{u})) := by
  intro h
  cases k with
  | zero =>
    obtain ⟨x,hx,_⟩ := h
    obtain ⟨_,lt,_⟩ := element hx
    simp at lt
  | succ k =>
    rw [Nat.cast_add_one]
    exact ⟨_,(ordinary_step _).1,ordinary_step _⟩

theorem below_omega {x : ZFSet.{u}} (hx : x ∈ Ω) : FiniteOrdinal x := by
  obtain ⟨k,rfl⟩ := (natural _).mp hx
  refine ⟨ordinal_code _,small_discrete k,?_⟩
  intro y hy
  obtain ⟨i,rfl⟩ := (natural _).mp ((ordinal_code _).1 _ (nat_in k) _ hy)
  exact small_discrete i

theorem contains_omega (o : OrdinalSet n) (inf : ¬ FiniteOrdinal n) : Ω ⊆ n := by
  have h : ω ≤ n.rank := by
    by_contra! e
    exact inf (below_omega ((rank_code o) ▸ order_code.mpr e))
  intro x hx
  obtain ⟨α,ha,rfl⟩ := element hx
  rw [← rank_code o]
  exact order_code.mpr (ha.trans_le h)

theorem infinite_of_contains (o : OrdinalSet n) (h : Ω ⊆ n) : ¬ FiniteOrdinal n := by
  have nod : ¬ Discrete Ω := by
    intro d
    obtain ⟨i,hi,s⟩ := d ⟨_,nat_in 0,rfl⟩
    obtain ⟨k,rfl⟩ := (natural _).mp hi
    have e := s.2.2 _ (nat_in (k+1))
    have k' : ord (k : Ordinal.{u}) ∈ ord ((↑(k+1 : ℕ)) : Ordinal.{u}) :=
      order_code.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self _))
    exact e.elim (mem_asymm k') (fun w => mem_irrefl _ (w ▸ k'))
  intro fin
  by_cases e : Ω = n
  · exact nod (e.symm ▸ fin.2.1)
  exact nod (fin.2.2 _ (ord_cut (ordinal_code _) o h e))

theorem initial_index (W : Space M) (hm : n ∈ M) (inf : Relative.Infinite M n) :
    Indexed M n := ⟨hm,n,hm,inf,identity_below W hm (fun _ h => h)⟩

theorem step_injective (o : OrdinalSet z) (hx : Step x z) (hy : Step y z) : x = y := by
  rcases o.2.2 _ hx.1 _ hy.1 with lt|eq|gt
  · exact ((hx.2.2 _ hy.1).elim (mem_asymm lt) (fun e => mem_irrefl _ (e ▸ lt))).elim
  · exact eq
  exact ((hy.2.2 _ hx.1).elim (mem_asymm gt) (fun e => mem_irrefl _ (e ▸ gt))).elim

theorem infinite_limit (W : Space M) (hm : n ∈ M) (inf : Relative.Infinite M n) :
    Limit n := by
  have o := inf.1.1
  have inc := contains_omega o inf.2
  have wm : Ω ∈ M := by
    by_cases e : Ω = n
    · exact e.symm ▸ hm
    exact W.down hm (ord_cut (ordinal_code _) o inc e)
  have z0 : ord 0 ∈ Ω := order_code.mpr Ordinal.omega0_pos
  refine ⟨⟨_,inc z0,rfl⟩,?_⟩
  intro i hi
  by_contra! top
  have max (x) (hx : x ∈ n) (neq : x ≠ i) : x ∈ i :=
    (o.2.2 x hx i hi).resolve_right (fun e => e.elim neq (top _ hx))
  have prev : Ω ⊆ i := by
    intro x hx
    refine max _ (inc hx) ?_
    rintro rfl
    obtain ⟨k,rfl⟩ := (natural _).mp hx
    exact top _ (inc (nat_in (k+1))) (order_code.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k)))
  let R := pairSep (fun x y => (x = i ∧ y = ord 0) ∨
    (x ∈ Ω ∧ y ∈ Ω ∧ Step x y) ∨ (x ∉ Ω ∧ x = y)) n i
  have im := W.down hm hi
  have v := (two im wm).cons (W.down wm z0)
  have rm : R ∈ M := relation W hm im v _
    (((Test.eq Slot.new.up (parameter v 1).up.up).and
      (Test.eq Slot.new (parameter v 0).up.up)).or
      (((Test.mem Slot.new.up (parameter v 2).up.up).and
        ((Test.mem Slot.new (parameter v 2).up.up).and (Test.Step W Slot.new.up Slot.new))).or
        ((Test.mem Slot.new.up (parameter v 2).up.up).not.and (Test.eq Slot.new.up Slot.new))))
  apply inf.1.2 i hi
  refine thin_relation W hm (indexed_part W (initial_index W hm inf) o hi) rm ?_ ?_
  · intro x hx
    by_cases e : x = i
    · exact ⟨_,prev z0,rel_pair.mpr ⟨hx,prev z0,.inl ⟨e,rfl⟩⟩⟩
    by_cases l : x ∈ Ω
    · obtain ⟨k,rfl⟩ := (natural _).mp l
      have m := nat_in (k+1)
      rw [Nat.cast_add_one] at m
      exact ⟨_,prev m,rel_pair.mpr ⟨hx,prev m,.inr (.inl ⟨l,m,ordinary_step _⟩)⟩⟩
    exact ⟨_,max _ hx e,rel_pair.mpr ⟨hx,max _ hx e,.inr (.inr ⟨l,rfl⟩)⟩⟩
  intro x y z xz yz
  have zero (a) (h : Step a (ord (0 : Ordinal.{u}))) : False := by
    obtain ⟨_,lt,_⟩ := element h.1
    simp at lt
  obtain ⟨_,zi,p⟩ := rel_pair.mp xz
  obtain ⟨_,_,q⟩ := rel_pair.mp yz
  rcases p with ⟨rfl,rfl⟩|⟨_,zw,h⟩|⟨xw,rfl⟩ <;>
    rcases q with ⟨e,m⟩|⟨_,w,k⟩|⟨yw,rfl⟩
  · exact e.symm
  · exact (zero _ k).elim
  · exact (yw z0).elim
  · exact (zero _ (m ▸ h)).elim
  · exact step_injective ((o.sub hi).sub zi) h k
  · exact (yw zw).elim
  · exact (xw (m.symm ▸ z0)).elim
  · exact (xw w).elim
  · rfl

end ClosedSites.Shared
end
