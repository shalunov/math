import IU8101ProductOpen

/-! Forward readout of play events on the original block. Bit tests on
points use metric openness, without asserting continuity of the entire code. -/
open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem ball_open {Y d R x y : M.obj} {n : N M} (a : Metric M Y d R)
    (hx : M.mem x Y) (hy : M.mem y Y) (e : Close M d n x y) :
    ∃ m : N M, ∀ z, M.mem z Y → Close M d m x z → Close M d n z y := by
  obtain ⟨g,b,h,w⟩ := a.rounded _ _ _ _ hx hy ((a.balls _ _ _ hx hy).mp e)
  refine ⟨plus n g,fun z hz c => ?_⟩
  have v := (a.balls _ _ _ hz hx).mp (a.flip hx hz c)
  have t := a.triangle _ _ _ _ _ _ hz hx hy v w
  change Below M R _ (plus (S 0) b) _ _ at t
  rw [sp,zp,h] at t
  exact (a.balls _ _ _ hz hy).mpr ((a.refined hz hy _ _ _).mpr t)

variable {X Dm C R I U : M.obj}

theorem pack_stream (p : Codes M X Dm C R) (I : M.obj) :
    Stream (product M X Dm I) (pack M Dm C I) := by
  refine ⟨fun v => packV (V.const _) (V.const _) (V.const _) v,
    fun x => (packed M Dm C I x.val).sub,fun k => ?_⟩
  have v := packV (V.const Dm) (V.const C) (V.const I) (V.root M)
  apply test_open ((V.const k.v).mem v)
  intro x h
  let i := lo k
  have w := (pack_bit _ _ _ _ _ _).mp h
  have b := (mem_code _ _ _ _ _).mp w.2
  rw [asN_v] at b
  have d := p.atCoord i
  have hx := ((mem_part _ _ _ _).mp x.property).2 _ w.1
  obtain ⟨m,u⟩ := ball_open d.dist hx (d.dense.2.1 (hi (hi k))) b.2
  refine ⟨m,fun y g => (pack_bit _ _ _ _ _ _).mpr ⟨w.1,?_⟩⟩
  rw [mem_code,asN_v]
  exact ⟨(hi k).ok,u _ (((mem_part _ _ _ _).mp y.property).2 _ w.1) (g i w.1)⟩

def player (M : Model.{u}) (Dm C I x : M.obj) :=
  (plays M).addr (play (packed M Dm C I x))

theorem packedV (Dm C I : M.obj) {x : Γ → M.obj} (v : V A x) :
    RV A (fun z => packed M Dm C I (x z)) :=
  packV (V.const _) (V.const _) (V.const _) v

theorem playerV (Dm C I : M.obj) {x : Γ → M.obj} (v : V A x) :
    V A (fun z => player M Dm C I (x z)) :=
  (packedV Dm C I v).bit.graph.ord (V.const (graphOf (M:=M) (fun _ => 0)))

def GoodWord (M : Model.{u}) (X Dm C I U : M.obj) (w : N M) :=
  ∀ x, M.mem x (Part M X I) → IU821FO.InCyl (packed M Dm C I x) w →
    M.mem (player M Dm C I x) U

theorem good_word_d (X Dm C I U : M.obj) {w : Γ → N M} (n : Num A w) :
    D A (fun a => GoodWord M X Dm C I U (w a)) := by
  apply D.all
  let z := V.last A
  exact (z.mem (V.const _)).imp ((IU821FO.inCylD (packedV _ _ _ z) n.up).imp
    ((playerV _ _ _ z).mem (V.const _)))

theorem numeral_test (p : Codes M X Dm C R) (I : M.obj) (i j : N M) :
    Test (product M X Dm I) (fun x => bit (packed M Dm C I x) i = bool j) := by
  have d := (pack_stream p I).bits i
  by_cases h : j = 0
  · rw [h,b0]
    apply d.neg.congr
    intro x
    change (¬ M.mem i.v (packed M Dm C I x).v) ↔ _
    unfold bit
    split
    · exact iff_of_false (fun k => k ‹_›) nz
    · exact iff_of_true ‹_› rfl
  · rw [show bool j = 1 from ite_eq_right h]
    exact d.congr fun x => (IU821FO.bit_one (a:=packed M Dm C I x) (i:=i)).symm

theorem word_test (p : Codes M X Dm C R) (I : M.obj) (w : N M) :
    Test (product M X Dm I) (fun x => IU821FO.InCyl (packed M Dm C I x) w) := by
  unfold IU821FO.InCyl
  apply test_all
  · intro Δ W i x n v
    exact (n.lt (Num.const _)).imp
      ((IU821FO.bitD (packedV _ _ _ v) n).eq (((Num.const w).look n).bool))
  exact fun i => (test_const _ _).imp (numeral_test p I i (look w i))

theorem play_open (p : Codes M X Dm C R) (I : M.obj)
    (o : (plays M).IsOpen ((plays M).test U)) :
    Test (product M X Dm I) (fun x => M.mem (player M Dm C I x) U) := by
  have k : Test (product M X Dm I) (fun x =>
      ∃ w : N M, GoodWord M X Dm C I U w ∧ IU821FO.InCyl (packed M Dm C I x) w) :=
    test_ex (fun n v => (good_word_d X Dm C I U n).and (IU821FO.inCylD (packedV _ _ _ v) n))
      (fun w => (test_const _ _).and (word_test p I w))
  apply k.on_chart ((playerV Dm C I (V.root M)).mem (V.const U))
  intro x
  constructor
  · rintro ⟨w,g,h⟩
    exact g _ x.property h
  · intro h
    obtain ⟨n,e⟩ := o (play (packed M Dm C I x.val)) h
    exact ⟨_,fun y _ a => e (play (packed M Dm C I y))
      ⟨IU821FO.agreeCyl a,fun _ _ => rfl⟩,IU821FO.own _ n⟩

theorem forward_product (p : Codes M X Dm C R) (I : M.obj)
    {P : Plays M → Prop} (b : (plays M).Borel P) :
    (product M X Dm I).Borel (fun x => P (play (packed M Dm C I x.val))) := by
  have all : (plays M).Sigma (M.power (plays M).box) :=
    ⟨fun _ h _ => (M.power_spec _ _).mpr h,
      fun _ _ _ h _ => (M.power_spec _ _).mpr h,
      fun _ _ _ _ _ h _ => (M.power_spec _ _).mpr h,
      fun _ _ _ h _ => (M.power_spec _ _).mpr h⟩
  obtain ⟨E,_,e⟩ := b _ all
  have j : (plays M).Borel ((plays M).test E) := Eq.mpr
    (congrArg (plays M).Borel (funext fun x => propext (e x))) b
  have v : DefMap M (player M Dm C I) := fun t => playerV _ _ _ t
  have k := pull (test_const (product M X Dm I) True) v (fun x _ => ⟨play (packed _ _ _ _ x.val),rfl⟩)
    (fun _ _ o => (test_const _ True).and (play_open p I o)) E j
  intro S σ
  obtain ⟨H,t,w⟩ := k.borel S σ
  exact ⟨H,t,fun x => (w x).trans ((and_iff_right trivial).trans (e _))⟩

end IU8101.FO
