import IU11121LexMeasure
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

def TailSide (V : ZFCModel.{0}) (flag a d : V.obj) :=
  (flag = V.empty → ¬ LexBit V d a) ∧ (flag ≠ V.empty → ¬ LexBit V a d)

theorem tail_trans (md : V.Map d V.omega V.two) (ma : V.Map a V.omega V.two)
    (me : V.Map e V.omega V.two) (l : TailSide V f a d) (r : TailSide V f d e) : TailSide V f a e := by
  constructor
  · intro h lt
    rcases lex_cases ma md with rfl|p|p
    · exact r.1 h lt
    · exact r.1 h (lex_trans ma lt p)
    exact l.1 h p
  intro h lt
  rcases lex_cases md me with rfl|p|p
  · exact l.2 h lt
  · exact r.2 h p
  exact l.2 h (lex_trans me lt p)

theorem lex_asym (ma : V.Map a V.omega V.two) (md : V.Map d V.omega V.two)
    (l : LexBit V a d) : ¬ LexBit V d a := fun r => lex_left ma (lex_trans md l r) rfl

theorem tail_cases (ma : V.Map a V.omega V.two) (md : V.Map d V.omega V.two) (f : V.obj) :
    TailSide V f a d ∨ TailSide V f d a := by
  have h := lex_asym ma md
  unfold TailSide
  by_cases hf : f = V.empty <;> tauto

def Approached (V : ZFCModel.{0}) (z d : V.obj) :=
  ∀ n, V.mem n V.omega → ∃ r, V.mem r d ∧ SameBelow V z r n

theorem lex_boundary (sp : Space V V.omega x) (dx : V.sub d x)
    (ne : ∃ r, V.mem r d) (flag : V.obj) :
    ∃ z, V.mem z x ∧ Approached V z d ∧ ∀ r, V.mem r d → TailSide V flag r z := by
  obtain ⟨F,hF⟩ := V.cut (V.power x) (push d (V.env flag)) (fun s =>
    ∃ a, V.mem a (s 1) ∧ ∀ r, V.mem r (s 1) → TailSide V (s 2) a r → V.mem r (s 0))
    (by unfold TailSide LexBit FirstBit; treeCode V <;> exact 0)
  have read (a) : V.mem a F ↔ V.sub a x ∧
      ∃ b, V.mem b d ∧ ∀ r, V.mem r d → TailSide V flag b r → V.mem r a :=
    (hF _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  have mp (a) (ha : V.mem a d) := (sp a).mp (dx a ha)
  have tail (a) (ha : V.mem a d) : TailSide V flag a a :=
    ⟨fun _ e => lex_left (mp _ ha) e rfl,fun _ e => lex_left (mp _ ha) e rfl⟩
  obtain ⟨a,ha⟩ := ne
  have pf : Proper V x F := by
    refine ⟨(read _).mpr ⟨fun _ h => h,a,ha,fun z hz _ => dx _ hz⟩,?_,?_⟩
    · intro l hl
      obtain ⟨sub,v,hv,all⟩ := (read _).mp hl
      exact ⟨sub,v,all _ hv (tail _ hv)⟩
    intro l m w hl hm wx meet
    obtain ⟨_,u,hu,ul⟩ := (read _).mp hl
    obtain ⟨_,v,hv,vm⟩ := (read _).mp hm
    apply (read w).mpr
    refine ⟨wx,?_⟩
    rcases tail_cases (mp _ hu) (mp _ hv) flag with h|h
    · exact ⟨v,hv,fun r hr e => meet _ (ul _ hr (tail_trans (mp _ hv) (mp _ hu) (mp _ hr) h e))
        (vm _ hr e)⟩
    exact ⟨u,hu,fun r hr e => meet _ (ul _ hr e)
      (vm _ hr (tail_trans (mp _ hu) (mp _ hv) (mp _ hr) h e))⟩
  obtain ⟨g,hg,ug⟩ := ultra pf
  obtain ⟨z,hz,sel⟩ := point sp ug
  have approx (r) (hr : V.mem r d) (n) (hn : V.mem n V.omega) :
      ∃ s, V.mem s d ∧ TailSide V flag r s ∧ SameBelow V z s n := by
    obtain ⟨t,ht⟩ := V.cut d (push flag (V.env r)) (fun w => TailSide V (w 1) (w 2) (w 0))
      (by unfold TailSide LexBit FirstBit; treeCode V <;> exact 0)
    have sub : V.sub t x := fun _ m => dx _ ((ht _).mp m).1
    have tf := (read _).mpr ⟨sub,r,hr,fun _ m l => (ht _).mpr ⟨m,l⟩⟩
    obtain ⟨l,lg,cl⟩ := finite_test sp ug.1 hz sel (omega_init hn)
    obtain ⟨w,cap⟩ := intersection V.laws t l
    have wg := ug.1.2.2 _ _ w (hg _ tf) lg (fun _ m => sub _ ((cap _).mp m).1)
      (fun _ m k => (cap _).mpr ⟨m,k⟩)
    obtain ⟨s,sw⟩ := (ug.1.2.1 _ wg).2
    obtain ⟨st,sl⟩ := (cap _).mp sw
    obtain ⟨sd,e⟩ := (ht _).mp st
    exact ⟨s,sd,e,(eq_below (V := V) ((sp _).mp hz) (mp _ sd) hn).mpr
      (fun i hi => (cl s sl i hi).symm)⟩
  refine ⟨z,hz,fun n hn => ?_,fun r hr => ⟨?_,?_⟩⟩
  · obtain ⟨s,m,_,q⟩ := approx a ha n hn
    exact ⟨s,m,q⟩
  · rintro f ⟨n,hn,bef⟩
    obtain ⟨s,_,e,eq⟩ := approx r hr _ (V.laws.infinity.1.2 _ hn)
    exact e.1 f ⟨n,hn,close_left bef eq⟩
  rintro f ⟨n,hn,bef⟩
  obtain ⟨s,_,e,eq⟩ := approx r hr _ (V.laws.infinity.1.2 _ hn)
  exact e.2 f ⟨n,hn,close_right bef eq⟩

end
end IU11121.ProductSpace
