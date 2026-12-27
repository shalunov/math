import IU891Freeze
import IU881Compress

/-! The independent-pair step for separated random blocks in §8.9.1.
Every violation produces a specific counterexample to the printed basic
single-oracle fact (inv:eq:degree-5), even with conull success. -/
open IU16410 IU823FO IU881 Classical
noncomputable section
namespace IU891
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

def Escape (b : Real M) :=
  ∃ v : Real M, ¬ TLe v b ∧ Fair M (fun z => TLe v (join b z))

structure Translated (M : Model.{u}) (b : Real M) (L : M.obj) : Prop where
  proper : IU882.Ultra M (degrees M) L
  law : ∀ B, M.sub B (degrees M) →
    (M.mem B L ↔ Fair M (fun z => M.mem (degree (join b z)) B))

structure Independent (M : Model.{u}) (Y V G H L K : M.obj) (a b : Real M) : Prop where
  left : Maps M Y (degrees M) G
  right : Maps M Y (degrees M) H
  one : Translated M a L
  two : Translated M b K
  law : ∀ B, M.sub B (cross M (degrees M) (degrees M)) →
    (Almost M V (fun y => M.mem (M.ordered (read M G y) (read M H y)) B) ↔
      Almost M L (fun d => Almost M K (fun e => M.mem (M.ordered d e) B)))

variable {X U S P W I A Y V G H L K F i : M.obj} {a b : Real M}

/-- Transfer along this particular graph, for an internally definable event. -/
theorem descend (r : Realizes M X U Y V F) {p : M.obj → Prop} (d : D (base M) p)
    (h : Almost M U (fun x => p (read M F x))) : Almost M V p := by
  obtain ⟨B,m⟩ := sep Y d
  have s : M.sub B Y := fun _ e => ((m _).mp e).1
  obtain ⟨C,hc,k⟩ := h
  have sub := (M.power_spec _ _).mp (r.source.1 _ hc)
  have a' : M.mem (pull M X F B) U := by
    apply r.source.2.2.2.1 _ _ hc _ (pull_sub _ _ _)
    intro x hx
    have w := sub _ hx
    exact (mem_pull _ _ _ _).mpr ⟨w,(m _).mpr ⟨r.graph.2 x w,k x hx⟩⟩
  exact ⟨B,(r.push _ s).mpr a',fun _ h' => ((m _).mp h').2⟩

theorem shared_outside_forces_escape (ad : AD M) (t : Independent M Y V G H L K a b)
    (p : Almost M V (fun y => SharedOutside b (read M G y) (read M H y))) :
    Escape b := by
  let C := cross M (degrees M) (degrees M)
  obtain ⟨B,m⟩ := sep C (sharedD b (IU881.firstV (IU823FO.V.root M)) (secondV (IU823FO.V.root M)))
  have sub : M.sub B C := fun _ h => ((m _).mp h).1
  have q : Almost M V (fun y => M.mem (M.ordered (read M G y) (read M H y)) B) := by
    obtain ⟨E,he,k⟩ := p
    refine ⟨E,he,fun y hy => (m _).mpr ⟨?_,?_⟩⟩
    · obtain ⟨v,r,s,_⟩ := k y hy
      obtain ⟨_,_,_,u,_⟩ := r
      obtain ⟨_,_,_,w,_⟩ := s
      exact in_cross ((mem_degrees _).mpr ⟨_,u⟩) ((mem_degrees _).mpr ⟨_,w⟩)
    · rw [fst_pair,snd_pair]
      exact k y hy
  obtain ⟨d,hd,k⟩ := t.one.proper.witness ((t.law B sub).mp q)
  obtain ⟨x,rfl⟩ := (mem_degrees _).mp hd
  have g : Almost M K (SharedOutside b (degree x)) := by
    obtain ⟨E,he,u⟩ := k
    refine ⟨E,he,fun e h => ?_⟩
    have z := ((m _).mp (u e h)).2
    rwa [fst_pair,snd_pair] at z
  obtain ⟨v,bad,B',hb,e⟩ := freeze_real ad t.two.proper x b g
  refine ⟨v,bad,?_⟩
  apply ((t.two.law B' (t.two.proper.sub hb)).mp hb).mono
  exact fun _ h => (below_deg _ _).mp (e _ h)

theorem avoid_fixed (s : SourceMarginal M X U S P W I A) (hi : M.mem i I)
    (b : Real M) :
    Almost M U (fun x => ¬ below M (read M (second M (read M S x)) i) (degree b)) := by
  let table := graphOn M M.omega (fun c => (downReal M b (asN M c)).v)
  have valAt (n : N M) : read M table n.v = (downReal M b n).v := by
    unfold table
    rw [rd_graph (downV (RV.const b) (Num.norm (IU823FO.V.root M))).v n.ok,asN_v]
  obtain ⟨B,m⟩ := sep (sourceSpace M P I)
    (belowD ((secondV (IU823FO.V.root M)).rd (IU823FO.V.const i)) (IU823FO.V.const (degree b))).neg
  have sub : M.sub B (sourceSpace M P I) := fun _ h => ((m _).mp h).1
  have g : M.mem (pull M X S B) U := by
    apply (s.law B sub).mpr
    refine ⟨P,s.pref.2.1,fun p hp => ?_⟩
    apply (Slots.avoid_list table (asN M i)).mono
    intro z hz
    refine (m _).mpr ⟨in_cross hp (vector_in _ _ _),?_⟩
    rw [snd_pair,vector_get _ _ hi,below_deg]
    intro le
    obtain ⟨n,hn⟩ := down_surj ((join_r _ _).trans le)
    exact hz n ((valAt n).trans (congrArg Real.v hn))
  exact ⟨_,g,fun _ h => ((m _).mp ((mem_pull _ _ _ _).mp h).2).2⟩

def Supplies (M : Model.{u}) (U S i F G : M.obj) :=
  Almost M U (fun x => below M (read M (second M (read M S x)) i) (read M G (read M F x)))

/-- A collision at the same input position, across any two independent
target positions of the actual realization, produces a fixed forbidden real. -/
theorem collision_escape (ad : AD M) (r : Realizes M X U Y V F)
    (s : SourceMarginal M X U S P W I A) (hi : M.mem i I)
    (t : Independent M Y V G H L K a b)
    (g : Supplies M U S i F G) (h : Supplies M U S i F H) : Escape b := by
  apply shared_outside_forces_escape ad t
  apply descend r (sharedD b ((IU823FO.V.const G).rd (IU823FO.V.root M)) ((IU823FO.V.const H).rd (IU823FO.V.root M)))
  obtain ⟨B,hb,g'⟩ := Almost.both r.source
    (Almost.both r.source g h) (avoid_fixed s hi b)
  refine ⟨B,hb,fun x hx => ?_⟩
  obtain ⟨⟨left,right⟩,bad⟩ := g' x hx
  obtain ⟨v,w,eq,_,_⟩ := show below M (read M (second M (read M S x)) i)
    (read M G (read M F x)) from left
  rw [eq] at left right bad
  exact ⟨v,left,right,fun e => bad ((below_deg _ _).mpr e)⟩

end IU891
