import IU4102FinitePresentation
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def SlotMap (w Z C b m : V) : Prop :=
  graph m (el Z) (fun g => RankedRoster w C b g)

def slotMapF (w Z C b m : Nat) : F :=
  both (.all (.imp (.mem 0 (m+1)) (ex (ex (both (.mem 1 (Z+3))
    (both (rankedRosterF (w+3) (C+3) (b+3) 0) (pairF 2 1 0)))))))
    (.all (.imp (.mem 0 (Z+1)) (totalF (m+1) 0)))

theorem slotMapS (s : Nat → V) (w Z C b m : Nat) :
    sat (slotMapF w Z C b m) s ↔ SlotMap (s w) (s Z) (s C) (s b) (s m) := by
  simp only [slotMapF,SlotMap,graph,el,sat,exS,andS,rankedRosterS,pairS,totalS,push]

def Aligned (B E i b m : V) : Prop :=
  ∀ D U J T f g r s k l x y p q, val B D J → val B U T → val J i f → val T i g →
    val m D r → val m U s → val f k x → val g l y → val r k p → val s l q →
    (rel E i x y ↔ rel E b p q)

def alignedF (B E i b m : Nat) : F :=
  .all <| .all <| .all <| .all <| .all <| .all <| .all <| .all <| .all <| .all <|
    .all <| .all <| .all <| .all <|
    .imp (valF (B+14) 13 11) <| .imp (valF (B+14) 12 10) <|
    .imp (valF 11 (i+14) 9) <| .imp (valF 10 (i+14) 8) <|
    .imp (valF (m+14) 13 7) <| .imp (valF (m+14) 12 6) <|
    .imp (valF 9 5 3) <| .imp (valF 8 4 2) <| .imp (valF 7 5 1) <| .imp (valF 6 4 0) <|
    iffF (relF (E+14) (i+14) 3 2) (relF (E+14) (b+14) 1 0)

theorem alignedS (s : Nat → V) (B E i b m : Nat) :
    sat (alignedF B E i b m) s ↔ Aligned (s B) (s E) (s i) (s b) (s m) := by
  simp only [alignedF,Aligned,sat,valS,iffS,relS,push]

def AlignedAt (w Z C B E i b : V) : Prop := ∃ m, SlotMap w Z C b m ∧ Aligned B E i b m

theorem FixedBank.typedAt {w a L W C E P A G K M X B D J i f : V}
    (h : FixedBank w a L C E W P A G K M X B) (dj : val B D J) (jf : val J i f) :
    RankedRoster w C i f := by
  have ev := ((h.eval D J).mp dj).2
  exact (ev.2 i f (typed ev.1 jf).1 jf).choose_spec.2.1

theorem FixedDiagram.alignAtZero (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O Z i r : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) (zr : void r) (ra : le r a)
    (fixed : ∃ D₀, D₀ ∈ X ∧ ∀ D, D ∈ Z → D ∈ X ∧ meet R i D₀ D) :
    AlignedAt w Z C B E i r := by
  obtain ⟨I,S,z,u,v,t,plan⟩ := actualCoordinatePlan H hw ad cnt
  obtain ⟨D₀,d₀,ed⟩ := fixed
  obtain ⟨J₀,j₀⟩ := total h.family d₀
  obtain ⟨N,read⟩ := classProbes H h hw ha lad tw ia j₀
  obtain ⟨m,gm,em⟩ := makeGraph (A := el Z) (B := fun f => RankedRoster w C r f) H ⟨Z,fun _ => Iff.rfl⟩
    (ProbeRoster w L P B N i I S z u v t)
    (ex (both (pairF 1 2 0) (probeRosterF 3 4 5 6 7 8 9 10 11 12 13 14 2 0)))
    (push w (push L (push P (push B (push N (push i (push I (push S (push z
      (push u (push v fun _ => t)))))))))))
    (by intros; simp only [exS,andS,pairS,probeRosterS,push])
    (fun _ _ _ p => retype (probeRosterTyped plan.root.2 p)
      fun _ _ v => (zeroCode tw ra zr).mpr (typed (probeRosterTyped plan.root.2 p) v).2)
    (fun D _ => probeRosterExists H w L P B N i I S z u v t D)
  refine ⟨m,gm,?_⟩
  intro D U J T f g R' S' k l x y p q' dj ut jf tg dr us kx ly kp lq
  obtain ⟨dz,r'⟩ := (em D R').mp dr
  obtain ⟨uz,s'⟩ := (em U S').mp us
  have left := ed D dz
  have right := ed U uz
  have eq := read D U J T f g k l x y left.1 right.1 left.2 right.2 dj ut jf tg kx ly
    (typed (h.toFixedBank.typedAt dj jf) kx).2 (typed (h.toFixedBank.typedAt ut tg) ly).2
  have bin := probeRealExact H plan ia ((r'.2 k p).mp kp).2 ((s'.2 l q').mp lq).2
  exact eq.trans (bin.symm.trans ((rankZeroEquality H tw ra zr).trans
    (and_iff_right (typed (typed gm dr).2 kp).2 |>.trans
      (and_iff_right (typed (typed gm us).2 lq).2))).symm)

end IU4102.Native
