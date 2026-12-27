import IU11122FiniteSectionTest

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

theorem obs_active_tag (rc : Rays V S c) (book : OpenBook V S c K H)
    (rq : RecipeQueries V K J T q) (n : V.obj) (mi : V.mem i V.omega) :
    Observed V S c (fun z => ActiveTag V q H n z i) := by
  obtain ⟨l,m,a,_,_,ma,ent⟩ := rq.entry mi
  have seen : Observed V S c (fun z => V.mem z (V.app H a)) :=
    ⟨_,(book.2.1.2 _ ma).1,fun _ _ => Iff.rfl⟩
  refine obs_congr (obs_and rc.1 (obs_const rc.1 (l = n)) seen) ?_
  intro z _
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨m,a,_,ent,(book.2.1.2 _ ma).2,h⟩
  rintro ⟨m',a',h,e,v,mem⟩
  obtain ⟨e₁,_,rfl⟩ := rq.unique ent e
  exact ⟨e₁,by rw [map_at book.2.1 v]; exact mem⟩

theorem obs_active_window (rc : Rays V S c) (book : OpenBook V S c K H)
    (rq : RecipeQueries V K J T q) (n W : V.obj) :
    Observed V S c (fun z => WindowActive V q H n z W) := by
  let R : GroundRelation V := fun s i z => V.mem i (s 0) → ActiveTag V (s 1) (s 2) (s 3) z i
  have dr : InternallyCodedRelation V R := fun idx i z =>
    (D.atom V i (idx 0)).imp (dActiveTag V (idx 1) (idx 2) (idx 3) z i)
  refine obs_all rc.1 (enumerate_nat V) dr (push W (push q (push H (V.env n)))) ?_
  intro i mi
  exact obs_congr (obs_or rc.1 (obs_const rc.1 (¬ V.mem i W))
    (obs_active_tag rc book rq n mi)) (fun _ _ => or_iff_not_imp_left.trans
      (imp_congr_left not_not))

theorem obs_window_hit (rc : Rays V S c) (book : OpenBook V S c K H)
    (rq : RecipeQueries V K J T q) (en : Enumerated V L) (b μ a f n r : V.obj) :
    Observed V S c (fun z => WindowHit V b μ a f q H L n z r) := by
  let R : GroundRelation V := fun s W z =>
    WindowCharge V (s 0) (s 1) (s 2) (s 3) W (s 4) ∧ WindowActive V (s 5) (s 6) (s 7) z W
  have dr : InternallyCodedRelation V R := fun idx W z =>
    (dWindowCharge V (idx 0) (idx 1) (idx 2) (idx 3) W (idx 4)).both
      (dWindowActive V (idx 5) (idx 6) (idx 7) z W)
  exact obs_some rc.1 en dr (push b (push μ (push a (push f (push r (push q (push H (V.env n))))))))
    fun W _ => obs_and rc.1 (obs_const rc.1 (WindowCharge V b μ a f W r))
      (obs_active_window rc book rq n W)

def AllCharges (V : ZFCModel.{0}) (b μ a f q H L Q p n z : V.obj) :=
  ∀ r, V.mem r Q → V.mem r p → WindowHit V b μ a f q H L n z r

theorem dAllCharges (V : ZFCModel.{0}) (b μ a f q H L Q p n z : Nat) :
    V.D (fun s => AllCharges V (s b) (s μ) (s a) (s f) (s q) (s H) (s L) (s Q) (s p) (s n) (s z)) := by
  unfold AllCharges
  repeat' first | apply dWindowHit | apply D.every | apply D.imp | apply D.atom

theorem obs_all_charges (rc : Rays V S c) (book : OpenBook V S c K H)
    (rq : RecipeQueries V K J T q) (en : Enumerated V L) (rat : Enumerated V Q)
    (b μ a f p n : V.obj) :
    Observed V S c (AllCharges V b μ a f q H L Q p n) := by
  let R : GroundRelation V := fun s r z => V.mem r (s 0) →
    WindowHit V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) z r
  have dr : InternallyCodedRelation V R := fun idx r z =>
    (D.atom V r (idx 0)).imp (dWindowHit V (idx 1) (idx 2) (idx 3) (idx 4) (idx 5)
      (idx 6) (idx 7) (idx 8) z r)
  refine obs_all rc.1 rat dr
    (push p (push b (push μ (push a (push f (push q (push H (push L (V.env n))))))))) ?_
  intro r _
  exact obs_congr (obs_or rc.1 (obs_const rc.1 (¬ V.mem r p))
    (obs_window_hit rc book rq en b μ a f n r)) (fun _ _ => or_iff_not_imp_left.trans
      (imp_congr_left not_not))

/-- All levels have full parameter mass relative to the same a.
This event is Borel in the real variable, inside V. -/
theorem full_parameter_locus (rc : Rays V S c) (book : OpenBook V S c K H)
    (rq : RecipeQueries V K J T q) (alg : Algebra V j x b)
    (pr : Probability V.toSets x b μ) (mf : V.Map f V.omega b)
    (ma : V.mem a b) (tb : SectionTable V S b q H f X U) :
    ∃ B, V.mem B c ∧ ∀ z, V.mem z B ↔ V.mem z S ∧
      ∀ n, V.mem n V.omega → Stronger V.toSets μ a (V.app U (V.ordered n z)) := by
  obtain ⟨L,sm,fin⟩ := finite_alphabet (V.refl_bound V.omega)
  have en : Enumerated V L := onto_of_small sm ⟨_,(fin _).mpr (finite_zero V _)⟩
  obtain ⟨Q,h,hQ,mh,oh⟩ := ratio_codes V
  let R : GroundRelation V := fun s n z => AllCharges V (s 0) (s 1) (s 2) (s 3)
    (s 4) (s 5) (s 6) (s 7) (s 8) n z
  have dr : InternallyCodedRelation V R := fun idx n z =>
    dAllCharges V (idx 0) (idx 1) (idx 2) (idx 3) (idx 4) (idx 5) (idx 6) (idx 7) (idx 8) n z
  have obs := obs_all rc.1 (enumerate_nat V) dr
    (push b (push μ (push a (push f (push q (push H (push L (push Q (V.env (V.app μ a))))))))))
    (fun n _ => obs_all_charges rc book rq en ⟨h,mh,oh⟩ b μ a f (V.app μ a) n)
  apply realize_observed rc.1
  refine obs_congr obs ?_
  intro z mz
  apply forall_congr'
  intro n
  apply imp_congr_right
  intro mn
  have me := (tb.2.1.2 _ ((tb.1 _).mpr ⟨_,_,mn,mz,rfl⟩)).1
  refine Iff.trans ?_ (full_section_iff alg pr mf ma fin me (tb.2.2 n mn z mz)).symm
  exact ⟨fun all r mr => all r ((hQ _).mpr ((pr.2.2.1 _ ma).2.1 r mr).1) mr,
    fun all r _ mr => all r mr⟩

end
end IU11122
