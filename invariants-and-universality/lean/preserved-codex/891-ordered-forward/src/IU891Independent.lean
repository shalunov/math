import IU891Joint

/-! The retained Independent interface, on any two distinct original
target sites in either order and without a law hypothesis on the pair. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
open IU881.Freeze
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k l : N M}
variable {p q x y B C E I a b R s t : M.obj} {W T : Word M} {w : Table M}
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

theorem reverse_pair (ad : AD M) (h : T.site i s) (g : T.site j t) (l : j < i)
    (B : M.obj) :
    Big M T.full (fun q => M.mem (M.ordered (read M (position T.w T.n i s) q)
      (read M (position T.w T.n j t) q)) B) ↔
    Big M (rowLaw T.w i s) (fun d => Big M (rowLaw T.w j t) (fun e => M.mem (M.ordered d e) B)) := by
  have u := row_translated h
  have v := row_translated g
  have e := T.random _ h.1 h.2.1
  have f := T.random _ g.1 g.2.1
  obtain ⟨L,m⟩ := sep (cross M (degrees M) (degrees M))
    (((secondV (V.root M)).ord (IU881.firstV (V.root M))).mem (V.const B))
  have a (x y) (hx : M.mem x (degrees M)) (hy : M.mem y (degrees M)) :
      M.mem (M.ordered y x) L ↔ M.mem (M.ordered x y) B := by
    rw [m,and_iff_right (in_cross hy hx),snd_pair,fst_pair]
  have z := separated T.valid l h.1 f e g.2.2 h.2.2 L
  apply Iff.trans _ (Iff.trans z _)
  · apply big_congr (wordUltra T.valid)
    intro q hq
    exact (a _ _ ((position_maps h.1 e h.2.2).2 _ hq) ((position_maps g.1 f g.2.2).2 _ hq)).symm
  apply Iff.trans (b:=Big M (rowLaw T.w j t)
    (fun y => Big M (rowLaw T.w i s) (fun x => M.mem (M.ordered x y) B)))
  · exact big_congr v.proper (fun _ hy => big_congr u.proper (fun _ hx => a _ _ hx hy))
  rw [translated_pair v u (P:=fun y x => M.mem (M.ordered x y) B)
      (fun x y => (y.ord x).mem (V.const _)),
    translated_pair u v (P:=fun x y => M.mem (M.ordered x y) B)
      (fun x y => (x.ord y).mem (V.const _))]
  exact (interchange ad (p:=fun x y => M.mem (M.ordered (degree (join (T.par i s) x))
    (degree (join (T.par j t) y))) B) (fun x y =>
      ((V.degree (joinV (RV.const _) x)).ord (V.degree (joinV (RV.const _) y))).mem (V.const _))).symm

theorem selected_independent (ad : AD M) (h : T.site i s) (g : T.site j t)
    (ne : M.ordered i.v s ≠ M.ordered j.v t) :
    Independent M T.outcomes T.full (position T.w T.n i s) (position T.w T.n j t)
      (rowLaw T.w i s) (rowLaw T.w j t) (T.par i s) (T.par j t) := by
  have e := T.random _ h.1 h.2.1
  have f := T.random _ g.1 g.2.1
  refine ⟨position_maps h.1 e h.2.2,position_maps g.1 f g.2.2,
    row_translated h,row_translated g,fun B _ => ?_⟩
  rcases total i j with (rfl|l)|l
  · exact joint_degrees ad h g (fun eq => ne (eq ▸ rfl)) B
  · exact separated T.valid l g.1 e f h.2.2 g.2.2 B
  · exact reverse_pair ad h g l B

theorem selected_single (h : T.site j t) (B : M.obj) :
    Big M T.full (fun q => M.mem (read M (position T.w T.n j t) q) B) ↔
    Fair M (fun z => M.mem (degree (join (T.par j t) z)) B) := by
  have d := (V.root M).mem (V.const B)
  have a := row_translated h
  exact (keep_event (wordUltra T.valid) a.proper
    (position_law T.valid h.1 (T.random _ h.1 h.2.1) h.2.2) d).symm.trans (translated_event a d)

theorem random_prefix_fresh {F : M.obj} (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site j t) (tag : M.mem (randIndex W T F j t).v W.tags)
    (B : M.obj) (s : M.sub B (degrees M)) :
    let k := randIndex W T F j t
    Fair M (fun z => M.mem (degree (join (T.par j t) z)) B) ↔
      Big M (wordLaw W.w k) (fun p => Fair M (fun z =>
        M.mem (read M (randSection W T F j t p)
          (vector M (W.rows k) (read M W.params k.v) z)) B)) :=
  (row_fair (asN M t) (fun z => M.mem (degree (join (T.par j t) z)) B)).symm.trans
    (random_prefix_law r h tag B s)

theorem category_prefix_fresh {F : M.obj} (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site j t) (tag : ¬ M.mem (randIndex W T F j t).v W.tags)
    (B : M.obj) (s : M.sub B (degrees M)) :
    let k := randIndex W T F j t
    Fair M (fun z => M.mem (degree (join (T.par j t) z)) B) ↔
      Big M (wordLaw W.w k) (fun p => IU882.Comeager M (fun z =>
        M.mem (read M (randSection W T F j t p) (IU882.cls z)) B)) :=
  (row_fair (asN M t) (fun z => M.mem (degree (join (T.par j t) z)) B)).symm.trans
    (category_prefix_law r h tag B s)

end IU891.Ordered
