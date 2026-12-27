import IU862BridgeNat

/-!
The native AD payoff is the internal image of the prescribed Baire
payoff under the even and odd graph projections. The strategy acts on
all internal finite histories, including those of nonstandard length.
-/
open IU16410 IU823FO IU882 Classical IU862.Native.Iteration
noncomputable section
namespace IU862.Native.Bridge.Game
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5200

def left (M : Model.{u}) (z : M.obj) (i : N M) := val M z (ev i)
def right (M : Model.{u}) (z : M.obj) (i : N M) := val M z (S (ev i))

theorem dLeft {z : Γ → M.obj} (d : V A z) :
    FnV A (fun t => left M (z t)) :=
  let j := Num.norm (V.last A)
  Num.val d.up (j.add j)

theorem dRight {z : Γ → M.obj} (d : V A z) :
    FnV A (fun t => right M (z t)) :=
  let j := Num.norm (V.last A)
  Num.val d.up (j.add j).s

theorem left_inside (z : M.obj) : Inside (left M z) :=
  (dLeft (V.root M)).internal z

theorem right_inside (z : M.obj) : Inside (right M z) :=
  (dRight (V.root M)).internal z

def columns (M : Model.{u}) (z : M.obj) :=
  M.ordered (graphOf (left M z)) (graphOf (right M z))

theorem dColumns : V (base M) (columns M) :=
  (dLeft (V.root M)).graph.ord (dRight (V.root M)).graph

theorem columns_play (z : M.obj) : pairPlay (left M z) (right M z) (columns M z) :=
  ⟨_,_,(left_inside z).graph,(right_inside z).graph,rfl⟩

theorem baire_map {z : M.obj} (h : IU822Internal.baire z) :
    Maps M M.omega M.omega z := by
  obtain ⟨w,hw,g⟩ := h
  obtain rfl := omega_iff.mp hw
  exact graph_iff.mp g

theorem columns_inj {z w : M.obj} (g : IU822Internal.baire z) (h : IU822Internal.baire w)
    (e : pairPlay (left M z) (right M z) (columns M w)) : z = w := by
  obtain ⟨p,q,hp,hq,eq⟩ := e
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
  have el := hp.fun_eq.symm.trans (left_inside w).graph.fun_eq
  have er := hq.fun_eq.symm.trans (right_inside w).graph.fun_eq
  have eqv (i : N M) : val M z i = val M w i := by
    rcases parity i with ⟨j,rfl|rfl⟩
    · exact congrFun el j
    · exact congrFun er j
  have gz := baire_map g
  have gw := baire_map h
  apply Raw.maps_eq_at gz gw
  intro x hx
  let i : N M := ⟨x,hx⟩
  have eqz := (app_val gz (i:=i) hx).mp ((app_read gz).mpr ⟨hx,rfl⟩)
  have eqw := (app_val gw (i:=i) hx).mp ((app_read gw).mpr ⟨hx,rfl⟩)
  exact eqz.trans ((congrArg N.v (eqv i)).trans eqw.symm)

/-- Replacement gives a payoff of genuine ordered pairs of natural columns. -/
theorem pair_payoff {P : M.obj} (p : ∀ z, IU822Internal.mem z P → IU822Internal.baire z) :
    ∃ W, (∀ t, M.mem t W → ∃ a b, pairPlay (M:=M) a b t) ∧
      ∀ z, IU822Internal.baire z →
        ((∃ t, pairPlay (left M z) (right M z) t ∧ M.mem t W) ↔ M.mem z P) := by
  obtain ⟨W,e⟩ := IU823FO.replace P dColumns
  refine ⟨W,?_,fun z g => ⟨?_,?_⟩⟩
  · intro t ht
    obtain ⟨w,_,rfl⟩ := (e t).mp ht
    exact ⟨_,_,columns_play w⟩
  · rintro ⟨t,play,ht⟩
    obtain ⟨w,hw,rfl⟩ := (e t).mp ht
    rw [columns_inj g (p w hw) play]
    exact hw
  · exact fun hz => ⟨_,columns_play z,(e _).mpr ⟨_,hz,rfl⟩⟩

theorem history_map {h : M.obj} {n : N M} :
    IU822Internal.history h n.v ↔ Maps M n.v M.omega h := by
  constructor
  · rintro ⟨w,hw,_,g⟩
    obtain rfl := omega_iff.mp hw
    exact graph_iff.mp g
  · exact fun g => ⟨_,native_omega M,n.ok,graph_iff.mpr g⟩

theorem history_space (M : Model.{u}) :
    ∃ D : M.obj, ∀ h, M.mem h D ↔ ∃ n, IU822Internal.history h n := by
  have d : D (base M) (fun h => ∃ n : N M, Maps M n.v M.omega h) := by
    apply D.exN
    exact dMapsVar (Num.norm (V.last _)).v (V.const _) (V.root M).up
  obtain ⟨D,e⟩ := sep (M.power (ProdObj M M.omega M.omega)) d
  refine ⟨D,fun h => (e h).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,n,g⟩
    exact ⟨n.v,history_map.mpr g⟩
  · rintro ⟨x,w,hw,hx,g⟩
    obtain rfl := omega_iff.mp hw
    let n : N M := ⟨x,hx⟩
    have a := graph_iff.mp g
    refine ⟨(M.power_spec _ _).mpr ?_,n,a⟩
    intro z hz
    obtain ⟨i,hi,rfl⟩ := (a.1 z).mp hz
    exact pair_mem (nat_sub_omega n i hi) (a.2 _ hi)

def length (M : Model.{u}) (h : M.obj) :=
  pick (0 : N M) (fun n => Maps M n.v M.omega h)

theorem dLength {h : Γ → M.obj} (d : V A h) : Num A (fun t => length M (h t)) :=
  Num.pick (r:=fun t n => Maps M n.v M.omega (h t))
    (dMapsVar (Num.norm (V.last A)).v (V.const _) d.up)

theorem length_eq {h : M.obj} {n : N M} (a : IU822Internal.history h n.v) :
    length M h = n := by
  have g := history_map.mp a
  apply pick_spec (p:=fun n : N M => Maps M n.v M.omega h) g
  intro k f
  apply N.ext
  apply M.ext
  intro i
  exact ⟨fun hi => ((app_read g).mp ((app_read f).mpr ⟨hi,rfl⟩)).1,
    fun hi => ((app_read f).mp ((app_read g).mpr ⟨hi,rfl⟩)).1⟩

def rounds (M : Model.{u}) (h : M.obj) := lo (div2 (length M h))

theorem dRounds {h : Γ → M.obj} (d : V A h) : Num A (fun t => rounds M (h t)) :=
  ((FnV.fixed (compDiv (M:=M) id).1).call (dLength d)).lo

def key (M : Model.{u}) (first : Prop) (h : M.obj) :=
  let n := rounds M h
  let k := cp n (IU823FO.history (left M h) (right M h) n)
  if first then k else cp k (left M h n)

theorem dKey (first : Prop) : Num (base M) (key M first) := by
  let d := V.root M
  have n := dRounds d
  have k := n.cp (Num.history (dLeft d) (dRight d) n)
  change Num (base M) (fun h => key M first h)
  by_cases t : first
  · simp only [key,ite_eq_left t]
    exact k
  · simp only [key,ite_eq_right t]
    exact k.cp ((dLeft d).call n)

theorem strategy_graph (first : Prop) {s : Fn M} (g : Inside s) :
    ∃ G : M.obj, IU822Internal.strategy G ∧
      ∀ h n, IU822Internal.history h n → ∀ b,
        IU822Internal.app G h b ↔ b = (s (key M first h)).v := by
  obtain ⟨D,e⟩ := history_space M
  obtain ⟨G,f,w⟩ := IU882.realize D M.omega _ ((FnV.fixed g).call (dKey first)).v
    (fun _ _ => N.ok _)
  refine ⟨G,⟨_,D,native_omega M,e,graph_iff.mpr f⟩,?_⟩
  intro h n hn b
  have t := (e h).mpr ⟨n,hn⟩
  rw [app_read f,and_iff_right t,w _ t]

theorem prefix_agrees {z h : M.obj} {n : N M} (g : IU822Internal.baire z)
    (p : IU822Internal.prefixOf z h n.v) (i : N M) (hi : i < n) :
    val M h i = val M z i := by
  have gh := history_map.mp p.1
  have gz := baire_map g
  exact N.ext ((app_val gz i.ok).mp ((p.2 _ hi _).mp ((app_val gh hi).mpr rfl)))

theorem prefix_code {z h : M.obj} {n k : N M} (g : IU822Internal.baire z)
    (p : IU822Internal.prefixOf z h n.v) (u : ev k ≤ n) :
    IU823FO.history (left M h) (right M h) k = IU823FO.history (left M z) (right M z) k := by
  apply (history_exact (left_inside _) (right_inside _) (left_inside _) (right_inside _) k).mpr
  intro i hi
  have odd := tll (evlt hi) u
  exact ⟨prefix_agrees g p _ (trans (IU823FO.next _) odd),prefix_agrees g p _ odd⟩

theorem first_key {z h : M.obj} {k : N M} (g : IU822Internal.baire z)
    (p : IU822Internal.prefixOf z h (ev k).v) :
    key M True h = cp k (IU823FO.history (left M z) (right M z) k) := by
  have eq : rounds M h = k := by
    rw [rounds,length_eq p.1,div_even,lo_cp]
  simp only [key,eq,ite_true,prefix_code g p (refl (ev k))]

theorem second_key {z h : M.obj} {k : N M} (g : IU822Internal.baire z)
    (p : IU822Internal.prefixOf z h (S (ev k)).v) :
    key M False h = cp (cp k (IU823FO.history (left M z) (right M z) k)) (left M z k) := by
  have eq : rounds M h = k := by
    rw [rounds,length_eq p.1,div_odd,lo_cp]
  have v : left M h k = left M z k := prefix_agrees g p _ (IU823FO.next (ev k))
  simp only [key,eq,ite_false,prefix_code g p (Or.inr (IU823FO.next (ev k))),v]

end IU862.Native.Bridge.Game

namespace IU862.Native.Bridge
open Game
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5200

/-- Native determinacy supplies the strategy on all finite Baire histories
for each payoff in this same membership structure. -/
theorem native_internal_ad (ad : AD M) : IU822Internal.internalAD M.obj := by
  intro P hp
  obtain ⟨W,wh,pay⟩ := pair_payoff hp
  rcases ad W wh with ⟨s,hs,win⟩|⟨s,hs,win⟩
  · obtain ⟨G,g,r⟩ := strategy_graph True hs
    refine ⟨G,g,Or.inl ?_⟩
    intro z hz follow
    apply (pay z hz).mp
    refine (win _ _ (left_inside z) (right_inside z) ?_).mpr trivial
    intro k
    obtain ⟨n,h,b,a,p,u,t⟩ := follow k.v (nat_iff.mpr k.ok)
    have e : n = (ev k).v := (add_iff k k).mp a
    subst n
    have y := (r h _ p.1 b).mp u
    rw [first_key (k:=k) hz p] at y
    rw [ite_true]
    exact N.ext (((app_val (baire_map hz) (ev k).ok).mp t).symm.trans y)
  · obtain ⟨G,g,r⟩ := strategy_graph False hs
    refine ⟨G,g,Or.inr ?_⟩
    intro z hz follow he
    refine (win _ _ (left_inside z) (right_inside z) ?_).mp ((pay z hz).mpr he)
    intro k
    obtain ⟨m,n,h,b,a,v,p,u,t⟩ := follow k.v (nat_iff.mpr k.ok)
    have e : m = (ev k).v := (add_iff k k).mp a
    subst m
    have e : n = (S (ev k)).v := succ_iff.mp v
    subst n
    have y := (r h _ p.1 b).mp u
    rw [second_key (k:=k) hz p] at y
    rw [ite_false]
    exact N.ext (((app_val (baire_map hz) (S (ev k)).ok).mp t).symm.trans y)

end IU862.Native.Bridge
end
