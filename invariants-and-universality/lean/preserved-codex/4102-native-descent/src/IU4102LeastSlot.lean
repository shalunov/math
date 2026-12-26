import IU4102CodeLift
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def HighSlot (L i b k : V) : Prop :=
  ∃ j, rel L i k j ∧ le b j

def highSlotF (L i b k : Nat) : F :=
  ex (both (relF (L+1) (i+1) (k+1) 0) (alt (.mem (b+1) 0) (.eq (b+1) 0)))

theorem highSlotS (s : Nat → V) (L i b k : Nat) :
    sat (highSlotF L i b k) s ↔ HighSlot (s L) (s i) (s b) (s k) := by
  simp only [highSlotF,HighSlot,exS,andS,relS,orS,sat,push,le]

def FirstHighSlot (L i b k : V) : Prop :=
  HighSlot L i b k ∧ ∀ q, q ∈ k → ¬HighSlot L i b q

def firstHighSlotF (L i b k : Nat) : F :=
  both (highSlotF L i b k)
    (.all (.imp (.mem 0 (k+1)) (.imp (highSlotF (L+1) (i+1) (b+1) 0) .bot)))

theorem firstHighSlotS (s : Nat → V) (L i b k : Nat) :
    sat (firstHighSlotF L i b k) s ↔ FirstHighSlot (s L) (s i) (s b) (s k) := by
  simp only [firstHighSlotF,FirstHighSlot,andS,highSlotS,sat,push,Not]

theorem ladderInternalDomain (H : ZF V) {w a L i : V} (hw : omega w) (oi : ord i)
    (lad : ladder w a L) (ia : le i a) (li : lim i) :
    ∃ D : V, ord D ∧ ∀ k : V, k ∈ D ↔ LadderDomain L i k := by
  obtain ⟨l,il⟩ := total lad.1 (x := i) ⟨ia,li⟩
  have iffVal (k j : V) : rel L i k j ↔ val l k j :=
    ⟨fun ⟨p,ip,kj⟩ => (unique lad.1 ip il) ▸ kj,fun kj => ⟨l,il,kj⟩⟩
  have read {D : V} (g : graph l (el D) (el i)) :
      ∀ k : V, k ∈ D ↔ LadderDomain L i k := by
    intro k
    exact ⟨fun h => by
      obtain ⟨j,kj⟩ := total g h
      exact ⟨j,(iffVal k j).mpr kj⟩,
      fun ⟨j,h⟩ => (typed g ((iffVal k j).mp h)).1⟩
  rcases lad.2 i l il with h|h
  · exact ⟨i,oi,read h.1⟩
  · exact ⟨w,omegaOrd H hw,read h.1⟩

/-- For either frozen nominal limit ladder convention, find its unique
least actual physical index whose coordinate can host the source rank.
This uses internal Separation and Foundation, not external well-foundedness. -/
theorem leastHighSlot (H : ZF V) {w a L i b : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) (ia : le i a) (li : lim i) (bi : b ∈ i) :
    ∃ k, ∀ q, FirstHighSlot L i b q ↔ q = k := by
  obtain ⟨D,oD,dom⟩ := ladderInternalDomain H hw (leOrd ha ia) lad ia li
  obtain ⟨l,il⟩ := total lad.1 (x := i) ⟨ia,li⟩
  have inhabited : ∃ k, k ∈ D ∧ HighSlot L i b k := by
    rcases lad.2 i l il with h|h
    · have br : rel L i b b := ⟨l,il,h.2 b bi⟩
      exact ⟨b,(dom b).mpr ⟨b,br⟩,b,br,.inr rfl⟩
    · obtain ⟨k,j,kj,bj⟩ := h.2.2 b bi
      exact ⟨k,(dom k).mpr ⟨j,l,il,kj⟩,j,⟨l,il,kj⟩,.inl bj⟩
  obtain ⟨B,eB⟩ := sep H D (HighSlot L i b) (highSlotF 1 2 3 0)
    (push L (push i fun _ => b)) (by intro; simp only [highSlotS,push])
  obtain ⟨q,d,h⟩ := inhabited
  obtain ⟨k,kB,min'⟩ := H.2.1 B (fun n => n q ((eB q).mpr ⟨d,h⟩))
  obtain ⟨kD,kH⟩ := (eB k).mp kB
  have spec : FirstHighSlot L i b k :=
    ⟨kH,fun v vk vH => min' v vk ((eB v).mpr ⟨oD.1 k kD v vk,vH⟩)⟩
  refine ⟨k,fun p => ⟨?_,fun e => e.symm ▸ spec⟩⟩
  intro pH
  obtain ⟨j,pj,_⟩ := pH.1
  have pD := (dom p).mpr ⟨j,pj⟩
  rcases comparable H oD pD kD with (b'|e)|b'
  · exact (spec.2 p b' pH.1).elim
  · exact e
  · exact (pH.2 k b' spec.1).elim

end IU4102.Native
