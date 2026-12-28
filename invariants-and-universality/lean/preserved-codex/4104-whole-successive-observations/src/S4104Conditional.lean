import S4104Result
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace IU4104.Successive
open IU4102 IU4103 IU4103.Form IU4101 IU4102.Native
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ K P j m z o : V}

/-- The all-predecessor ladder is available internally. This is only a
nonvacuity check. The conclusion below ranges over *all* ladders. -/
theorem fullLadderExists (H : ZF V) (w a : V) : ∃ L, ladder w a L := by
  obtain ⟨T,t⟩ := allIndices H a
  obtain ⟨D,h⟩ := sep H T lim (limF 0) (fun _ => a)
    (by intro; simp only [limS,push])
  have dom : internal (fun i => le i a ∧ lim i) :=
    ⟨D,fun i => (h i).trans (and_congr_left fun _ => t i)⟩
  let R := fun i l : V => maps l i i ∧ ∀ x y, val l x y ↔ x ∈ i ∧ y = x
  obtain ⟨L,g,e⟩ := makeGraph (B:=fun _ => True) H dom R
    (ex (both (pairF 1 2 0) (both (mapsF 0 2 2)
      (.all (.all (iffF (valF 2 1 0) (both (.mem 1 4) (.eq 0 1))))))))
    (fun _ => w)
    (by intros; simp only [R,exS,andS,pairS,mapsS,iffS,valS,sat,push])
    (fun _ _ _ _ => trivial) (by
      intro i _
      obtain ⟨f,gf,q⟩ := idGraph (A:=el i) (B:=el i) H ⟨i,fun _ => Iff.rfl⟩ (fun _ u => u)
      exact ⟨f,fun r => ⟨fun b => graphEq H b.1 gf
        (fun x y => (b.2 x y).trans (q x y).symm),fun eq =>
          eq.symm ▸ (show R i f from ⟨gf,q⟩)⟩⟩)
  refine ⟨L,g,fun i l v => .inl ?_⟩
  obtain ⟨_,p,u⟩ := (e i l).mp v
  exact ⟨p,fun x xi => (u x x).mpr ⟨xi,rfl⟩⟩

/-- This is the unconditional target, not a theorem declaration. -/
def Printed (V : Type u) [Membership V V] : Prop :=
  ZF V → ∀ w : V, omega w → AD w →
    ∀ a : V, ord a → ¬void a → emb (el a) (el w) →
      (∃ L : V, ladder w a L) ∧ ∀ L : V, ladder w a L →
        (∃ C E Q : V, tower w a L C E Q) ∧
          ∀ C E Q : V, tower w a L C E Q →
          ∀ θ K : V, ord θ → Observations Q a θ K →
          ∀ z o : V, void z → succ z o → Both w Q a θ K o

/-- The cut handoff for this *particular* tower and observation list.
Neither the no-injection premise nor any class-size conclusion occurs. -/
def ReturnedCuts (Q a θ K : V) :=
  ∃ P j m, PrefixGeometry Q a P ∧ Attained Q P a ∧ CutPullback Q a P θ K j m

/-- The alternative raw-presentation input does not even mention K. -/
def RawInputs (w a Q : V) := ∃ P X B W p,
  PrefixGeometry Q a P ∧ Attained Q P a ∧
  Presentation w X B W a Q P p ∧ Simultaneous w X B W a

theorem returnedFromRaw (H : ZF V) (hw : omega w) (ot : ord θ)
    (tw : tower w a L C E Q) (r : Observations Q a θ K) (h : RawInputs w a Q) :
    ReturnedCuts Q a θ K := by
  obtain ⟨P,X,B,W,p,G,lo,pr,sim⟩ := h
  obtain ⟨z,_,hz⟩ := hw.1.1
  obtain ⟨j,m,u⟩ := commonDescent H G pr sim ot (r.legalEmpty hz)
    (rowSet tw.2.2.1 (.inr rfl))
  exact ⟨P,j,m,G,lo,u⟩

/-- Conditional only. No countability hypothesis on the observation ordinal. -/
theorem conditionalOnReturnedCuts
    (shared : ZF V → ∀ w a L C E Q : V, omega w → AD w → ord a →
      ¬void a → emb (el a) (el w) → ladder w a L → tower w a L C E Q →
      ∀ θ K : V, ord θ → Observations Q a θ K → ReturnedCuts Q a θ K) :
    Printed V := by
  intro H w hw ad a ha pos cnt
  refine ⟨fullLadderExists H w a,fun L lad => ⟨towerExists H hw ha lad,?_⟩⟩
  intro C E Q tw θ K ot r z o hz s
  obtain ⟨P,j,m,G,lo,h⟩ := shared H w a L C E Q hw ad ha pos cnt lad tw θ K ot r
  exact bothAfterPullback H hw ad ha pos ot lad tw hz s G lo r h

/-- Conditional adapter for the upstream geometry and family canonization
producers on the same presentation and membership structure. -/
theorem conditionalOnRawInputs
    (shared : ZF V → ∀ w a L C E Q : V, omega w → AD w → ord a →
      ¬void a → emb (el a) (el w) → ladder w a L → tower w a L C E Q →
      RawInputs w a Q) :
    Printed V := by
  apply conditionalOnReturnedCuts
  intro H w a L C E Q hw ad ha pos cnt lad tw θ K ot r
  exact returnedFromRaw H hw ot tw r (shared H w a L C E Q hw ad ha pos cnt lad tw)
end IU4104.Successive
