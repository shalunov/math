import NativePreservation1634

/-! Lift actual cardinals, their successors and the increasing enumeration
of infinite cardinals. These lifts identify the constants in each of the two
finite Cohen quotients without replacing the underlying generic. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace IU1634.Native
open IU16410 (ZFCModel)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj}
  {o a b k : V.obj}

theorem inc_next (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    (n : V.Next a b) (m : (carrier c g o).Card (inc g o b)) :
    (carrier c g o).Next (inc g o a) (inc g o b) := by
  refine ⟨m,(inc_mem c g h _ _).mpr n.2.1,?_⟩
  intro i ci u
  rcases Weak.weak_compare_ord (ordinary_laws c g h).toFragment m.1 ci.1 with e|t|t
  · exact .inl e
  · exact .inr t
  obtain ⟨x,hx,rfl⟩ := (inc_members g h _ _).mp t
  rcases n.2.2 x (card_reflect c g h ci) ((inc_mem c g h _ _).mp u) with e|e
  · exact .inl (congrArg _ e)
  · exact .inr ((inc_mem c g h _ _).mpr e)

def Preserves (c : Coded V P) (g : Generic P G) (o : V.obj) :=
  ∀ x, V.InfiniteCard x → (carrier c g o).Card (inc g o x)

theorem ccc_preserves (c : Coded V P) (g : Generic P G) (h : o ∈ G) (cc : Chain P V.omega) :
    Preserves c g o := by
  rintro x ⟨j,rfl|lt⟩
  · exact (world c g h).natural
  · exact chain_preserves c g h cc ⟨V.omega_card,.inl rfl⟩ j lt

theorem infinite_iff (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    (pr : Preserves c g o) (a : V.obj) :
    (carrier c g o).InfiniteCard (inc g o a) ↔ V.InfiniteCard a := by
  constructor
  · rintro ⟨m,r⟩
    exact ⟨card_reflect c g h m,r.imp (fun u => inc_injective c g h u) ((inc_mem c g h _ _).mp)⟩
  · exact fun m => ⟨pr _ m,m.2.imp (congrArg _) ((inc_mem c g h _ _).mpr)⟩

theorem inc_aleph (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    (pr : Preserves c g o) (e : V.IsAleph a k) :
    (carrier c g o).IsAleph (inc g o a) (inc g o k) := by
  obtain ⟨m,f,fm,i,r⟩ := e
  obtain ⟨u,d⟩ := inc_map c g h fm
  refine ⟨(infinite_iff c g h pr _).mpr m,inc g o f,u,?_,?_⟩
  · intro x y hx hy
    obtain ⟨v,hv,rfl⟩ := (inc_members g h _ _).mp hx
    obtain ⟨w,hw,rfl⟩ := (inc_members g h _ _).mp hy
    rw [d _ hv,d _ hw]
    exact (inc_mem c g h _ _).trans ((i v w hv hw).trans (inc_mem c g h _ _).symm)
  · intro x
    constructor
    · rintro ⟨t,n⟩
      obtain ⟨v,hv,rfl⟩ := (inc_members g h _ _).mp t
      obtain ⟨j,hj,l⟩ := (r _).mp ⟨hv,(infinite_iff c g h pr _).mp n⟩
      exact ⟨inc g o j,(inc_mem c g h _ _).mpr hj,(d _ hj).trans (congrArg _ l)⟩
    · rintro ⟨y,m,rfl⟩
      obtain ⟨j,hj,rfl⟩ := (inc_members g h _ _).mp m
      rw [d _ hj]
      obtain ⟨b,n⟩ := (r _).mpr ⟨j,hj,rfl⟩
      exact ⟨(inc_mem c g h _ _).mpr b,(infinite_iff c g h pr _).mpr n⟩

theorem constants (c : Coded V P) (g : Generic P G) (h : o ∈ G) (pr : Preserves c g o) :
    CardinalConstantsCorrect (carrier c g o) := by
  have a := V.laws.omegaOne_spec
  have b := V.laws.omegaTwo_spec
  exact ⟨inc_next c g h a (pr _ ⟨a.1,.inr a.2.1⟩),
    inc_next c g h b (pr _ ⟨b.1,.inr (b.1.1.1 _ b.2.1 _ a.2.1)⟩),
    inc_aleph c g h pr V.laws.K_spec⟩

theorem zfc_of_preservation (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    (pr : Preserves c g o) : (carrier c g o).ZFC :=
  (Syntax.models_zfc _).mp ((Syntax.constants_iff _).mpr
    ⟨(world c g h).axioms,constants c g h pr⟩)

def CorrectScale (c : Coded V P) (g : Generic P G) (o : V.obj) (v : Scale V) :=
  let E := carrier c g o
  E.ZFC ∧ Preserves c g o ∧ E.Next E.omegaTwo (inc g o v.c) ∧
    E.IsAleph E.omega (inc g o v.l) ∧ E.Next (inc g o v.l) (inc g o v.t)

theorem scale_correct (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    (pr : Preserves c g o) (v : Scale V) : CorrectScale c g o v := by
  have j := v.third.1
  have t := v.high.1
  have ab := V.laws.omegaTwo_spec
  have wc := j.1.1.1 _ j.2.1 _ (ab.1.1.1 _ ab.2.1 _ V.laws.omegaOne_spec.2.1)
  have wt : V.mem V.omega v.t :=
    v.limit.1.2.elim (fun e => e ▸ t.2.1) (fun l => t.1.1.1 _ t.2.1 _ l)
  exact ⟨zfc_of_preservation c g h pr,pr,inc_next c g h j (pr _ ⟨j.1,.inr wc⟩),
    inc_aleph c g h pr v.limit,inc_next c g h t (pr _ ⟨t.1,.inr wt⟩)⟩

theorem real_scales {v : Scale V} {D : Orders v} (a : D.Choices) :
    CorrectScale D.ground_codes.last a.stage.right V.empty v ∧
      CorrectScale D.ground_codes.reals a.minimal.left V.empty v :=
  ⟨scale_correct _ _ ((a.stage.factor _ _).mp a.top₃).2
      (ccc_preserves _ _ ((a.stage.factor _ _).mp a.top₃).2 (real_ccc D).1) v,
    scale_correct _ _ ((a.minimal.factor _ _).mp a.top₀).1
      (ccc_preserves _ _ ((a.minimal.factor _ _).mp a.top₀).1 (real_ccc D).2) v⟩

end IU1634.Native
