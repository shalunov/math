import IU8101BlockCount
import IU8101ADEnumeration

/-! Exact public play/real chart for the joint finite-prefix relation. -/
open IU16410 IU823FO IU8111 IU8111DC.LN
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200

def play (r : Real M) : Plays M :=
  (⟨bit r,bitIn r⟩,⟨fun _ => 0,graph_exists (Num.const _)⟩)

def Normal (p : Plays M) :=
  ∀ i : N M, bool (p.1.val i) = p.1.val i ∧ p.2.val i = 0

theorem play_normal (r : Real M) : Normal (play r) := fun i => ⟨bit_bool r i,rfl⟩

theorem play_read (r : Real M) : tape (play r).1.val = r :=
  Real.by_bit fun i => ((bitIn r).bit_tape i).trans (bit_bool _ _)

theorem normal_play {p : Plays M} (h : Normal p) : play (tape p.1.val) = p :=
  Prod.ext (Subtype.ext (funext fun i => (p.1.2.bit_tape i).trans (h i).1))
    (Subtype.ext (funext fun i => (h i).2.symm))

def leftReal (M : Model.{u}) (z : M.obj) :=
  (tape (val M (firstObj M (firstObj M z)))).v

def NormalAt (M : Model.{u}) (i : N M) (z : M.obj) :=
  bool (val M (firstObj M (firstObj M z)) i) = val M (firstObj M (firstObj M z)) i ∧
    val M (secondObj M (firstObj M z)) i = 0

theorem left_at (t : (triple M).X) : leftReal M ((triple M).addr t) = (tape t.1.1.val).v := by
  change leftReal M (M.ordered (M.ordered (graphOf t.1.1.val) (graphOf t.1.2.val)) t.2.v) = _
  rw [leftReal,fst_pair,fst_pair,t.1.1.2.graph.fun_eq]

theorem right_at (t : (triple M).X) : secondObj M ((triple M).addr t) = t.2.v :=
  snd_pair _ _

theorem normal_at (t : (triple M).X) (i : N M) :
    NormalAt M i ((triple M).addr t) ↔
      bool (t.1.1.val i) = t.1.1.val i ∧ t.1.2.val i = 0 := by
  change NormalAt M i (M.ordered (M.ordered (graphOf t.1.1.val) (graphOf t.1.2.val)) t.2.v) ↔ _
  rw [NormalAt,fst_pair,fst_pair,snd_pair,t.1.1.2.graph.fun_eq,t.1.2.2.graph.fun_eq]

theorem normal_test (M : Model.{u}) : Test (triple M) (fun z => ∀ i, NormalAt M i z) := by
  have a : IU8111DC.FamilyD (NormalAt M) := by
    intro Γ A i z h w
    have k := Num.val (fstD (fstD w)) h
    exact (k.bool.eq k).and ((Num.val (sndD (fstD w)) h).eq (Num.const _))
  apply test_all a
  intro i
  apply test_open (a (Num.const _) (V.root M))
  intro x h
  refine ⟨S i,fun y g => ?_⟩
  rw [normal_at] at h ⊢
  rwa [← g.1.1 i (next _),← g.1.2 i (next _)]

theorem left_stream (M : Model.{u}) : Stream (triple M) (leftReal M) := by
  refine ⟨fun v => (FnV.rd (fstD (fstD v))).tape.v,fun _ => (tape _).sub,fun i => ?_⟩
  apply test_open ((V.const _).mem (FnV.rd (fstD (fstD (V.root M)))).tape.v)
  intro x h
  refine ⟨S i,fun y g => ?_⟩
  change M.mem i.v (leftReal M ((triple M).addr x)) at h
  change M.mem i.v (leftReal M ((triple M).addr y))
  rw [left_at,← IU821FO.bit_one,x.1.1.2.bit_tape] at h
  rwa [left_at,← IU821FO.bit_one,y.1.1.2.bit_tape,← g.1.1 i (next _)]

theorem right_stream (M : Model.{u}) : Stream (triple M) (secondObj M) := by
  refine ⟨fun v => sndD v,fun t => by rw [right_at]; exact t.2.sub,fun i => ?_⟩
  apply test_open ((V.const _).mem (sndD (V.root M)))
  intro x h
  refine ⟨S i,fun y g => ?_⟩
  rw [right_at,← IU821FO.bit_one] at h
  rwa [right_at,← IU821FO.bit_one,← g.2 i (next _)]

def Joint (M : Model.{u}) (X Dm C R E I : M.obj) (t : Triple M) :=
  Normal t.1 ∧ BlockEdge M X Dm C R E I (tape t.1.1.val).v t.2.v

variable {X Dm C R E I x y : M.obj}

theorem joint_borel (h : CBER M X Dm C R E) (I : M.obj) :
    (triple M).Borel (Joint M X Dm C R E I) := by
  intro S σ
  obtain ⟨H,k,e⟩ := ((normal_test M).and
    (block_test h (left_stream M) (right_stream M) I)).borel S σ
  refine ⟨H,k,fun t => (e t).trans ?_⟩
  change (∀ i, NormalAt M i ((triple M).addr t)) ∧ BlockEdge M X Dm C R E I (leftReal M ((triple M).addr t)) (secondObj M ((triple M).addr t)) ↔ _
  rw [left_at,right_at]
  exact and_congr (forall_congr' (normal_at t)) Iff.rfl

theorem joint_iff (h : CBER M X Dm C R E) (a : M.sub I M.omega) (p : Plays M) (s : Real M) :
    Joint M X Dm C R E I (p,s) ↔
      ∃ x y, M.mem x (Part M X I) ∧ M.mem y (Part M X I) ∧
        p = play (packed M Dm C I x) ∧ s = packed M Dm C I y ∧ q M X E I x = q M X E I y := by
  constructor
  · rintro ⟨v,b⟩
    obtain ⟨x,y,hx,hy,k,l,e⟩ := (block_read h a (tape p.1.val) s).mp b
    have r : packed M Dm C I x = tape p.1.val := Real.ext k
    exact ⟨x,y,hx,hy,by rw [r,normal_play v],Real.ext l.symm,e⟩
  · rintro ⟨x,y,hx,hy,rfl,rfl,e⟩
    refine ⟨play_normal _,?_⟩
    change BlockEdge M X Dm C R E I (tape (play _).1.val).v _
    rw [play_read]
    exact (block_packed h a hx hy).mpr e

theorem joint_countable (h : CBER M X Dm C R E) (n : N M)
    (a : M.sub I (initial M n.v)) (p : Plays M) :
    AtMostCountable M (fun s => Joint M X Dm C R E I (p,s)) := by
  obtain ⟨g,u⟩ := block_countable h n a (tape p.1.val)
  exact ⟨g,fun x y b c => u x y b.2 c.2⟩

theorem finite_graphs (ad : AD M) (h : CBER M X Dm C R E) (n : N M)
    (a : M.sub I (initial M n.v)) :
    ∃ G H, Enumeration (Joint M X Dm C R E I) G H :=
  ad_enumeration M ad _ (joint_borel h I) (joint_countable h n a)

theorem graph_coverage (h : CBER M X Dm C R E) (a : M.sub I M.omega)
    {G H : M.obj} (g : Enumeration (Joint M X Dm C R E I) G H)
    (hx : M.mem x (Part M X I)) (hy : M.mem y (Part M X I)) :
    q M X E I x = q M X E I y ↔ ∃ i : N M, (triple M).test (read M G i.v)
      (play (packed M Dm C I x),packed M Dm C I y) := by
  rw [← g.covers]
  change _ ↔ Normal (play _) ∧ BlockEdge M X Dm C R E I (tape (play _).1.val).v _
  rw [and_iff_right (play_normal _),play_read]
  exact (block_packed h a hx hy).symm

end IU8101.FO
