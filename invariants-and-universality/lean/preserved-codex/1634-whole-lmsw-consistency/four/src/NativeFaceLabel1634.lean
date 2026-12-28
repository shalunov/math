import NativeFacePacking1634

/-! Each label is a map defined on the triple of present coordinates.
Its table lists the values of the guest for the assigned missing inputs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
open IU1634.Syntax.LMSW
noncomputable section
namespace Face
variable {V : ZFCModel.{0}} {K k m F H A B T U x y z w a b c d : V.obj}

inductive Side
  | first | second | third | fourth

def plug (V : ZFCModel.{0}) (i : Side) (t x : V.obj) : V.obj :=
  let a := π₀ V t
  let b := arg V t
  let c := res V t
  match i with
  | .first => quad V.toSets x a b c
  | .second => quad V.toSets a x b c
  | .third => quad V.toSets a b x c
  | .fourth => quad V.toSets a b c x

theorem plugDF {Z : Type} {C : V.Ctx Z} {t x : Z → V.obj}
    (i : Side) (j : DF C t) (u : DF C x) : DF C (fun z => plug V i (t z) (x z)) := by
  have h : DF C (fun z => π₀ V (t z)) := fieldDF V false j
  have g := argDF V j
  have r := resDF V j
  cases i <;> unfold plug quad tri <;> dsimp only <;> repeat first | assumption | apply DF.ordered

def Record (V : ZFCModel.{0}) (K F H G : V.obj) (i : Side) (t s : V.obj) :=
  ∀ x v, V.atPair s x v ↔ V.mem x K ∧ V.mem v K ∧
    Seat V F H (π₀ V t) (arg V t) (res V t) x ∧ V.atPair G (plug V i t x) v

theorem recordDP {Z : Type} {C : V.Ctx Z} {t s : Z → V.obj} (K F H G : V.obj)
    (i : Side) (j : DF C t) (u : DF C s) :
    DP C (fun z => Record V K F H G i (t z) (s z)) := by
  unfold Record
  apply DP.every
  apply DP.every
  apply DP.iff (DP.atPair u.up.up (DF.here _).up (DF.here _))
  apply DP.both
  · slots1634
  apply DP.both
  · slots1634
  exact (seatDP F H (fieldDF V false j.up.up) (argDF V j.up.up) (resDF V j.up.up)
    (DF.here _).up).both (DP.atPair (DF.const _ G) (plugDF i j.up.up (DF.here _).up) (DF.here _))

variable {G : V.obj}
theorem record_exists (p : Pack V K) (f : Ranks V V.omegaTwo K F)
    (h : Ranks V V.omegaOne V.omegaTwo H) (g : V.Map G p.U K) (i : Side)
    {t : V.obj} (m : V.mem t p.T) :
    ∃ s, V.mem s p.S ∧ Record V K F H G i t s := by
  let cond := fun x y => Seat V F H (π₀ V t) (arg V t) (res V t) x ∧
    V.atPair G (plug V i t x) y
  obtain ⟨s,r⟩ := V.defineRel K K cond
    ((seatDP F H (DF.const _ _) (DF.const _ _) (DF.const _ _) (DF.here _).up).both
      (DP.atPair (DF.const _ G) (plugDF i (DF.const _ t) (DF.here _).up) (DF.here _)))
  have recd : Record V K F H G i t s := by
    intro x v
    constructor
    · intro u
      obtain ⟨a,b,ha,hb,e⟩ := r.1 _ u
      obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
      exact ⟨ha,hb,(r.2 _ _ ha hb).mp u⟩
    · exact fun u => (r.2 _ _ u.1 u.2.1).mpr u.2.2
  refine ⟨s,(p.tables _).mpr ⟨fun _ l => (p.pair _).mpr (r.1 _ l),?_⟩,recd⟩
  have w : Narrow V V.omega (Seat V F H (π₀ V t) (arg V t) (res V t)) := by
    obtain ⟨a,b,ha,hb,rfl⟩ := (p.triple _).mp m
    obtain ⟨y,z,hy,hz,rfl⟩ := (p.pair _).mp hb
    simp only [arg,res,π₀_pair,π₁_pair]
    exact seat_width f h ha hy hz
  obtain ⟨D,sz,l⟩ := w
  apply IU16410.ZFCModel.trans _ sz
  obtain ⟨R,u⟩ := V.defineRel s D (fun y x => ∃ v, y = V.ordered x v) (by slots1634)
  apply disjoint_codes u
  · intro y hy
    obtain ⟨x,v,_,_,rfl⟩ := r.1 _ hy
    exact ⟨_,l _ ((recd x v).mp hy).2.2.1,v,rfl⟩
  · rintro y z x hy hz _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact congrArg _ ((map_at g ((recd x v).mp hy).2.2.2).symm.trans
      (map_at g ((recd x w).mp hz).2.2.2))

theorem label (p : Pack V K) (f : Ranks V V.omegaTwo K F)
    (h : Ranks V V.omegaOne V.omegaTwo H) (g : V.Map G p.U K) (i : Side) :
    ∃ L, V.Map L p.T K ∧ ∀ t, V.mem t p.T →
      ∃ s, V.ev p.read (V.app L t) = V.ordered t s ∧ Record V K F H G i t s := by
  obtain ⟨R,r⟩ := V.defineRel p.T K (fun t u =>
    ∃ s, V.ev p.read u = V.ordered t s ∧ Record V K F H G i t s) (by
      apply DP.some
      exact (DP.eq ((DF.const _ _).ev (DF.here _).up)
        ((DF.here _).up.up.ordered (DF.here _))).both
          (recordDP K F H G i (DF.here _).up.up (DF.here _)))
  apply select r
  intro t ht
  obtain ⟨s,m,l⟩ := record_exists p f h g i ht
  have j := (p.pairs _).mpr ⟨_,_,ht,m,rfl⟩
  exact ⟨_,(p.labels.2 _ j).1,s,p.recover _ j,l⟩

end Face
end
end IU1634.Native
