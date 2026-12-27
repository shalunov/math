import IU611FiniteBits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

variable {P : M.obj → M.obj → Prop}

def Combined (M : Sets.{u}) (i j v : M.obj) :=
  ∀ x, M.mem x v ↔ M.mem x i ∨ M.mem x j

def Covers (M : Sets.{u}) (P : M.obj → M.obj → Prop) (i j p : M.obj) :=
  ∀ a b, M.sub a i → Combined M j a b → P b p

omit z in
theorem coversD {i j p : α → M.obj} (d : DefRel M P) (hi : E.V i) (hj : E.V j) (hp : E.V p) :
    L.D E (fun z => Covers M P (i z) (j z) (p z)) := by
  unfold Covers Combined;repeat' first | apply two d | foStep

theorem finiteMeet (hn : M.mem n M.omega) (dp : DefRel M P)
    (mono : ∀ i p q, M.sub i n → M.mem p g → M.mem q g → M.sub q p → P i p → P i q)
    (step : ∀ i p, M.sub i n → M.mem p g → ∃ q, M.mem q g ∧ M.sub q p ∧ P i q)
    (hp : M.mem p g) : ∃ q, M.mem q g ∧ M.sub q p ∧ ∀ i, M.sub i n → P i q := by
  let K := fun i => M.sub i n → ∀ j p, M.sub j n → M.mem p g →
    ∃ q, M.mem q g ∧ M.sub q p ∧ Covers M P i j q
  have all : ∀ i, M.mem i M.omega → K i := by
    refine induct (P:=K) ?_ ?_ ?_
    · apply L.D.unary;unfold K;repeat' first | apply coversD dp | foStep
    · intro _ j p hj hp
      obtain ⟨q,hq,u,l⟩ := step _ _ hj hp
      refine ⟨_,hq,u,?_⟩
      intro a b e k
      have eq : b = j := z.ext _ _ (fun i => (k i).trans
        (or_iff_left fun w => z.empty_spec _ (e _ w)))
      exact eq.symm ▸ l
    intro i hi ih s j p hj hp
    have small : M.sub i n := fun _ e => s _ (succMem.mpr (.inl e))
    have m : M.mem i n := s _ (succMem.mpr (.inr rfl))
    obtain ⟨q,hq,u,l⟩ := ih small _ _ hj hp
    have sub : M.sub (adjoin M i j) n :=
      fun _ e => (adjoinH.mp e).elim (hj _) (fun t => t.symm ▸ m)
    obtain ⟨r,hr,v,w⟩ := ih small _ _ sub hq
    refine ⟨_,hr,fun _ k => u _ (v _ k),?_⟩
    intro a b e k
    obtain ⟨y,c,rfl|rfl⟩ := splitBit e
    · exact mono _ _ _ (fun _ e => ((k _).mp e).elim (hj _) (fun e => small _ (c _ e)))
        hq hr v (l _ _ c k)
    apply w y b c
    intro x
    rw [k,adjoinH,adjoinH,or_assoc];exact or_congr Iff.rfl or_comm
  obtain ⟨_,h,u,l⟩ := all _ hn (fun _ h => h) M.empty p
    (fun _ e => False.elim (z.empty_spec _ e)) hp
  exact ⟨_,h,u,fun i hi => l i i hi
    (fun _ => (or_iff_right (z.empty_spec _)).symm)⟩

def Three (M : Sets.{u}) (P : M.obj → M.obj → M.obj → Prop) :=
  ∀ {α : Type u} {E : Context M α} {i j k : α → M.obj}, E.V i → E.V j → E.V k →
    L.D E (fun a => P (i a) (j a) (k a))

theorem finiteSquare (hn : M.mem n M.omega) {P : M.obj → M.obj → M.obj → Prop} (dp : Three M P)
    (mono : ∀ i j p q, M.sub i n → M.sub j n → M.mem p g → M.mem q g → M.sub q p → P i j p → P i j q)
    (step : ∀ i j p, M.sub i n → M.sub j n → M.mem p g → ∃ q, M.mem q g ∧ M.sub q p ∧ P i j q)
    (hp : M.mem p g) :
    ∃ q, M.mem q g ∧ M.sub q p ∧ ∀ i j, M.sub i n → M.sub j n → P i j q := by
  obtain ⟨q,h,u,l⟩ := finiteMeet hn (P:=fun i p => ∀ j, M.sub j n → P i j p)
    (by apply L.D.binary;repeat' first | apply dp | foStep)
    (fun _ _ _ a b c d e j hj => mono _ j _ _ a hj b c d (e j hj))
    (fun i _ hi hp => finiteMeet hn (P:=P i)
      (by apply L.D.binary;apply dp <;> repeat' foStep)
      (fun _ _ _ j => mono _ _ _ _ hi j) (fun _ _ j => step _ _ _ hi j) hp) hp
  exact ⟨q,h,u,fun _ _ i j => l _ i _ j⟩

end IU611.Fusion
