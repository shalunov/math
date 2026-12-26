import L821Category

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

def guardBasis (s : List ℕ → ℕ) (h : List ℕ) (j : ℕ) : Basis :=
  fun w => (w.length = (track h).length ∧ w ≠ track h) ∨
    ∃ i, w = track (turnPair s h j i)

theorem guard_eq (s : List ℕ → ℕ) (h : List ℕ) (j : ℕ) :
    (requirements s).guard h j = basicOpen (guardBasis s h j) := by
  ext x
  change (x ∉ rawCylinder (track h) ∨ x ∈ ⋃ i,rawCylinder (track (turnPair s h j i))) ↔
    ∃ w, guardBasis s h j w ∧ x ∈ rawCylinder w
  constructor
  · rintro (bad|good)
    · exact ⟨_,Or.inl ⟨prefix_length _ _,bad⟩,prefix_self_in_rawCylinder x _⟩
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp good
      exact ⟨_,Or.inr ⟨i,rfl⟩,hi⟩
  · rintro ⟨w,(⟨len,ne⟩|⟨i,rfl⟩),hx⟩
    · refine Or.inl fun e => ne ?_
      change tapePrefix x w.length = w at hx
      rw [len] at hx
      exact hx.symm.trans e
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i,hx⟩)

theorem coded_bank {s : List ℕ → ℕ} (a : IFun z s) :
    openSequence M (bank s) := by
  let n := (IFun.fst z ℕ Word).split
  let w := IFun.snd z ℕ Word
  let h := n.app1.asList
  let u := h.tracked
  let k := IFun.snd z (ℕ × Word) ℕ
  have t := (a.turn (h.up ℕ) (n.app2.up ℕ) k).tracked
  have p := ((w.wlen.equal u.wlen).and (w.equal u).not).or ((w.up ℕ).equal t).ex
  exact ⟨fun m => guardBasis s (readList m.unpair.1) m.unpair.2,p.mem,fun _ => guard_eq _ _ _⟩

theorem IFun.firstNat {P : X → ℕ → Prop} (p : IPred z (fun t : X × ℕ => P t.1 t.2)) :
    IFun z (fun x => firstIndex (fun _ => P x) (fun _ => false)) := by
  classical
  let i := IFun.snd z X ℕ
  have c := p.or ((p.ex.not.up ℕ).and (i.equal (IFun.const z _ (0:ℕ))))
  have ex (x : X) : ∃ i, P x i ∨ (¬ ∃ j, P x j) ∧ i = 0 := by
    by_cases h : ∃ k, P x k
    · exact ⟨h.choose,Or.inl h.choose_spec⟩
    · exact ⟨0,Or.inr ⟨h,rfl⟩⟩
  refine (IFun.least c ex ((IFun.fst z ℕ ℕ).lt (IFun.snd z ℕ ℕ))).congr fun x => ?_
  by_cases h : ∃ k, P x k
  · rw [firstIndex,dite_eq_left h]
    apply le_antisymm
    · exact Nat.find_min' (ex x) (Or.inl (Nat.find_spec h))
    · exact Nat.find_min' h ((Nat.find_spec (ex x)).resolve_right fun r => r.1 h)
  · rw [firstIndex,dite_eq_right h]
    exact Nat.le_zero.mp (Nat.find_min' (ex x) (Or.inr ⟨h,rfl⟩))

def pickBlock (s : List ℕ → ℕ) (x : Tape) (h : List ℕ) (j : ℕ) : ℕ :=
  firstIndex (fun y i => y ∈ rawCylinder (track (turnPair s h j i))) x

theorem IFun.pick {s : List ℕ → ℕ} {h : X → List ℕ} {j : X → ℕ} {u : X → IC M}
    (a : IFun z s) (b : IFun z u) (c : IFun z h) (d : IFun z j) :
    IFun z (fun t => pickBlock s (u t).val (h t) (j t)) := by
  have r := (a.turn (c.up ℕ) (d.up ℕ) (IFun.snd z X ℕ)).tracked.readsWord (b.up ℕ)
  exact IFun.firstNat (P:=fun t k =>
    (u t).val ∈ rawCylinder (track (turnPair s (h t) (j t) k))) r

theorem pick_hits {s : List ℕ → ℕ} {x : Tape} {h : List ℕ}
    (hx : x ∈ (requirements s).generic) (hh : x ∈ rawCylinder (track h)) (j : ℕ) :
    x ∈ rawCylinder (track (turnPair s h j (pickBlock s x h j))) :=
  firstIndex_spec (fun y i => y ∈ rawCylinder (track (turnPair s h j i))) x
    ((requirements s).generic_step hx (s:=h) hh j)

end IU821Internal

