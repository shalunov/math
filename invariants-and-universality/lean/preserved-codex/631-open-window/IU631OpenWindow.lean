import IU631OmegaWitness
import IU633Rectangles

/-! Actual ternary sufficiency of the open-window criterion from
Theorem 6.3.1, in the same arbitrary membership model as §§6.3.2–3. -/
open IU16410 IU823FO Classical
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}} {Q K P : M.obj}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/-- Three distinct tags lie in one member of the internal window family. -/
def OpenWindow3 (K P T : M.obj) :=
  triple M.mem K T ∧ ∃ I, M.mem I P ∧ M.sub T I

private def WindowDomain (K P a : M.obj) :=
  ∃ r T, M.mem r (cantor M) ∧ OpenWindow3 K P T ∧ a = M.ordered r T

/-- This is the original true range condition, with the entire real
coordinate available at each full internal tag set. -/
def OpenWindowRule3 (K P f : M.obj) :=
  graph M.mem f (WindowDomain K P) (fun γ => M.mem γ K) ∧
  ∀ B, (IU633FO.model M).full K B → ∀ γ, M.mem γ K →
    ∃ r T, M.mem r (cantor M) ∧ OpenWindow3 B P T ∧ app M.mem f (M.ordered r T) γ

private theorem edgeTyping {A B : M.obj → Prop} {F a b : M.obj}
    (g : graph M.mem F A B) (h : app M.mem F a b) : A a ∧ B b := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨x,y,hx,hy,d⟩ := g.1 p hp
  obtain ⟨rfl,rfl⟩ := op_inj (((op_iff M _ _ _).mp d).symm.trans ((op_iff M _ _ _).mp e))
  exact ⟨hx,hy⟩

private theorem full_from_rectangles {A B : M.obj}
    (h : (IU633FO.model M).full A B) : full M.mem B A := by
  obtain ⟨sub,f,⟨⟨range,sg,dom⟩,inj⟩,onto⟩ := h
  refine ⟨sub,f,⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨a,b,rfl,ha,hb⟩ := (IU633FO.cart_spec _ _ _).mp (range _ hp)
    exact ⟨a,b,ha,hb,(op_iff M _ _ _).mpr rfl⟩
  · intro a ha
    obtain ⟨b,hb,e⟩ := dom a ha
    exact ⟨b,⟨hb,(app_iff M _ _ _).mpr e⟩,fun v hv => sg ((app_iff M _ _ _).mp hv.2) e⟩
  · intro b hb
    obtain ⟨a,ha,e⟩ := onto b hb
    exact ⟨a,⟨ha,(app_iff M _ _ _).mpr e⟩,fun v hv => inj _ _ _ ((app_iff M _ _ _).mp hv.2) e⟩

private theorem full_to_rectangles {A B : M.obj}
    (h : full M.mem B A) : (IU633FO.model M).full A B := by
  obtain ⟨sub,f,g,v⟩ := h
  refine ⟨sub,f,⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro p hp
    obtain ⟨a,b,ha,hb,e⟩ := g.1 p hp
    exact (IU633FO.cart_spec _ _ _).mpr ⟨a,b,(op_iff M _ _ _).mp e,ha,hb⟩
  · intro a b c e d
    have e' := (app_iff M _ _ _).mpr e
    have d' := (app_iff M _ _ _).mpr d
    exact (read_spec g e').symm.trans (read_spec g d')
  · intro a ha
    obtain ⟨b,⟨hb,e⟩,_⟩ := g.2 a ha
    exact ⟨b,hb,(app_iff M _ _ _).mp e⟩
  · intro a b c e d
    have e' := (app_iff M _ _ _).mpr e
    have d' := (app_iff M _ _ _).mpr d
    exact (v _ (edgeTyping g e').2).unique ⟨(edgeTyping g e').1,e'⟩ ⟨(edgeTyping g d').1,d'⟩
  · intro b hb
    obtain ⟨a,⟨ha,e⟩,_⟩ := v b hb
    exact ⟨a,ha,(app_iff M _ _ _).mp e⟩

private def LeftSpec (Q U L : M.obj) :=
  ∀ q, M.mem q L ↔ M.mem q Q ∧ ∃ i, M.mem (M.ordered q i) U
private def RightSpec (K U T : M.obj) :=
  ∀ i, M.mem i T ↔ M.mem i K ∧ ∃ q, M.mem (M.ordered q i) U
private def leftSet (Q U : M.obj) := pick M.empty (LeftSpec Q U)
private def rightSet (K U : M.obj) := pick M.empty (RightSpec K U)

private theorem leftSpec (Q U : M.obj) : LeftSpec Q U (leftSet Q U) := by
  obtain ⟨L,h⟩ := sep (M:=M) Q (p:=fun q => ∃ i, M.mem (M.ordered q i) U) (by fo)
  rw [leftSet,pick_spec (p:=LeftSpec Q U) h (fun t ht => M.ext _ _ fun x => (ht x).trans (h x).symm)]
  exact h

private theorem rightSpec (K U : M.obj) : RightSpec K U (rightSet K U) := by
  obtain ⟨L,h⟩ := sep (M:=M) K (p:=fun i => ∃ q, M.mem (M.ordered q i) U) (by fo)
  rw [rightSet,pick_spec (p:=RightSpec K U) h (fun t ht => M.ext _ _ fun x => (ht x).trans (h x).symm)]
  exact h

private theorem leftV {Γ : Type u} {C : Ctx M Γ} {U : Γ → M.obj} (d : V C U) :
    V C (fun a => leftSet Q (U a)) := by
  apply V.pick (r:=fun a => LeftSpec Q (U a)) (V.const _)
  unfold LeftSpec
  fo

private theorem rightV {Γ : Type u} {C : Ctx M Γ} {U : Γ → M.obj} (d : V C U) :
    V C (fun a => rightSet K (U a)) := by
  apply V.pick (r:=fun a => RightSpec K (U a)) (V.const _)
  unfold RightSpec
  fo

private def winsValue (Q K P f J g U p : M.obj) :=
  ∃ a r b γ, OpenWindow3 K P (rightSet K U) ∧
    app M.mem J (leftSet Q U) (M.ordered a r) ∧
    app M.mem f (M.ordered r (rightSet K U)) γ ∧
    app M.mem g a b ∧ p = M.ordered b γ

private theorem winsDef (Q K P f J g : M.obj) :
    D (base M).up (fun p => winsValue Q K P f J g p.1 p.2) := by
  unfold winsValue OpenWindow3 triple sub IU16410.Sets.sub
  simp only [app_iff]
  repeat' first | with_reducible apply leftV | with_reducible apply rightV | fo1

private theorem wins_unique {f J g U p p' : M.obj} (h : OpenWindowRule3 K P f)
    (hJ : graph M.mem J (triple M.mem Q) (product M.mem (quot M) (cantor M)))
    (hg : graph M.mem g (fun a => M.mem a (quot M)) (fun b => M.mem b Q))
    (x : winsValue Q K P f J g U p) (y : winsValue Q K P f J g U p') : p = p' := by
  obtain ⟨a,r,b,γ,_,u,v,w,rfl⟩ := x
  obtain ⟨a',r',b',γ',_,u',v',w',rfl⟩ := y
  obtain ⟨rfl,rfl⟩ := op_inj ((read_spec hJ u).symm.trans (read_spec hJ u'))
  rw [(read_spec hg w).symm.trans (read_spec hg w'),(read_spec h.1 v).symm.trans (read_spec h.1 v')]

private theorem win_in_cart {f J g U p : M.obj} (h : OpenWindowRule3 K P f)
    (hg : graph M.mem g (fun a => M.mem a (quot M)) (fun b => M.mem b Q))
    (x : winsValue Q K P f J g U p) : M.mem p (IU633FO.cart M Q K) := by
  obtain ⟨a,r,b,γ,_,_,v,w,rfl⟩ := x
  exact (IU633FO.cart_spec _ _ _).mpr ⟨b,γ,rfl,(edgeTyping hg w).2,(edgeTyping h.1 v).2⟩

private def tripleObj (M : Model.{u}) (a b c : M.obj) :=
  M.sUnion (M.pair (M.pair a b) (M.pair c c))
private theorem tripleObj_mem (a b c u : M.obj) :
    M.mem u (tripleObj M a b c) ↔ u = a ∨ u = b ∨ u = c := by
  unfold tripleObj
  rw [M.union_spec]
  constructor
  · rintro ⟨p,hp,hu⟩
    rcases (M.pair_spec _ _ _).mp hp with rfl|rfl
    · exact ((M.pair_spec _ _ _).mp hu).elim Or.inl (fun x => .inr (.inl x))
    · exact .inr (.inr (((M.pair_spec _ _ _).mp hu).elim id id))
  · rintro (rfl|rfl|rfl)
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),(M.pair_spec _ _ _).mpr (.inr rfl)⟩
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩

private theorem matchingTriples {R B X T A I : M.obj} (subR : M.sub R Q) (subB : M.sub B K)
    (hX : triple M.mem R X) (hT : triple M.mem B T) (inside : M.sub T I)
    (rec : ∀ q t, M.mem q R → M.mem t B → M.mem t I → M.mem (M.ordered q t) A) :
    ∃ U, triple M.mem A U ∧ leftSet Q U = X ∧ rightSet K U = T := by
  obtain ⟨hX,x,y,z,xy,xz,yz,lx⟩ := hX
  obtain ⟨hT,a,b,c,ab,ac,bc,lt⟩ := hT
  have hx := (lx x).mpr (.inl rfl)
  have hy := (lx y).mpr (.inr (.inl rfl))
  have hz := (lx z).mpr (.inr (.inr rfl))
  have ha := (lt a).mpr (.inl rfl)
  have hb := (lt b).mpr (.inr (.inl rfl))
  have hc := (lt c).mpr (.inr (.inr rfl))
  let U := tripleObj M (M.ordered x a) (M.ordered y b) (M.ordered z c)
  have e (p : M.obj) := tripleObj_mem (M.ordered x a) (M.ordered y b) (M.ordered z c) p
  refine ⟨U,⟨?_,_,_,_,fun v => ab (op_inj v).2,fun v => ac (op_inj v).2,
    fun v => bc (op_inj v).2,e⟩,?_,?_⟩
  · intro p hp
    rcases (e _).mp hp with rfl|rfl|rfl
    · exact rec _ _ (hX _ hx) (hT _ ha) (inside _ ha)
    · exact rec _ _ (hX _ hy) (hT _ hb) (inside _ hb)
    · exact rec _ _ (hX _ hz) (hT _ hc) (inside _ hc)
  · apply M.ext
    intro q
    rw [leftSpec,lx]
    constructor
    · rintro ⟨_,i,m⟩
      rcases (e _).mp m with v|v|v
      · exact .inl (op_inj v).1
      · exact .inr (.inl (op_inj v).1)
      · exact .inr (.inr (op_inj v).1)
    · rintro (rfl|rfl|rfl)
      · exact ⟨subR _ (hX _ hx),a,(e _).mpr (.inl rfl)⟩
      · exact ⟨subR _ (hX _ hy),b,(e _).mpr (.inr (.inl rfl))⟩
      · exact ⟨subR _ (hX _ hz),c,(e _).mpr (.inr (.inr rfl))⟩
  · apply M.ext
    intro i
    rw [rightSpec,lt]
    constructor
    · rintro ⟨_,q,m⟩
      rcases (e _).mp m with v|v|v
      · exact .inl (op_inj v).2
      · exact .inr (.inl (op_inj v).2)
      · exact .inr (.inr (op_inj v).2)
    · rintro (rfl|rfl|rfl)
      · exact ⟨subB _ (hT _ ha),x,(e _).mpr (.inl rfl)⟩
      · exact ⟨subB _ (hT _ hb),y,(e _).mpr (.inr (.inl rfl))⟩
      · exact ⟨subB _ (hT _ hc),z,(e _).mpr (.inr (.inr rfl))⟩

/-- Given exact same-window rectangles for every full input, build the
one fixed ternary graph on the actual full product. -/
private theorem windowSuffices {f g q0 k0 : M.obj}
    (hf : OpenWindowRule3 K P f) (hq0 : M.mem q0 Q) (hk0 : M.mem k0 K)
    (hg : graph M.mem g (fun a => M.mem a (quot M)) (fun b => M.mem b Q))
    (onto : ∀ b, M.mem b Q → ∃! a, M.mem a (quot M) ∧ app M.mem g a b)
    (HJ : hits M.mem Q (product M.mem (quot M) (cantor M)))
    (rect : ∀ A, (IU633FO.model M).full (IU633FO.cart M Q K) A →
      ∃ T, (IU633FO.model M).retained Q K A P T) :
    hits M.mem (IU633FO.cart M Q K) (fun p => M.mem p (IU633FO.cart M Q K)) := by
  obtain ⟨J,hJ,rJ⟩ := HJ
  let QK := IU633FO.cart M Q K
  obtain ⟨X,hX⟩ := tripleSet (M:=M) QK
  let d := M.ordered q0 k0
  let v := fun U => pick d (winsValue Q K P f J g U)
  have vv : V (base M) v := V.pick (V.const d) (winsDef Q K P f J g)
  have ok (U : M.obj) : M.mem (v U) QK := by
    by_cases p : ∃ w, winsValue Q K P f J g U w
    · obtain ⟨w,e⟩ := p
      change M.mem (pick d (winsValue Q K P f J g U)) QK
      rw [pick_spec e (fun _ hp => wins_unique hf hJ hg hp e)]
      exact win_in_cart hf hg e
    · have no : ¬ ∃ w, winsValue Q K P f J g U w ∧
          ∀ z, winsValue Q K P f J g U z → z = w := by
        rintro ⟨w,w',_⟩; exact p ⟨w,w'⟩
      simpa [v,pick,no] using
        (IU633FO.cart_spec _ _ _).mpr ⟨q0,k0,rfl,hq0,hk0⟩
  obtain ⟨F,hF,val⟩ := graph_exists_on X (B:=fun p => M.mem p QK) vv (fun U _ => ok U)
  refine ⟨F,?_,?_⟩
  · rwa [show (fun U => M.mem U X) = triple M.mem QK from funext fun U => propext (hX U)] at hF
  · intro A hA p hp
    obtain ⟨q,γ,rfl,hq,hγ⟩ := (IU633FO.cart_spec _ _ _).mp hp
    obtain ⟨a,⟨ha,hag⟩,_⟩ := onto q hq
    obtain ⟨B,hB,rec⟩ := rect A (full_to_rectangles hA)
    obtain ⟨r,T,hr,⟨tag,I,hI,subI⟩,vT⟩ := hf.2 B hB γ hγ
    obtain ⟨t,_,_,_,_,_,l⟩ := tag.2
    have ht := (l t).mpr (.inl rfl)
    obtain ⟨R,hR,inc⟩ := rec I hI ⟨t,tag.1 _ ht,subI _ ht⟩
    obtain ⟨Y,hY,vJ⟩ := rJ R (full_from_rectangles hR) (M.ordered a r)
      ⟨a,r,ha,hr,(op_iff M _ _ _).mpr rfl⟩
    obtain ⟨U,hU,eqL,eqT⟩ := matchingTriples hR.1 hB.1 hY tag subI inc
    have w : winsValue Q K P f J g U (M.ordered q γ) := by
      refine ⟨a,r,q,γ,?_,eqL.symm ▸ vJ,?_,hag,rfl⟩
      · rw [eqT]
        exact ⟨⟨fun i hi => hB.1 _ (tag.1 _ hi),tag.2⟩,I,hI,subI⟩
      · rw [eqT]; exact vT
    have hex := val U ((hX _).mpr ⟨fun p hp => hA.1 _ (hU.1 _ hp),hU.2⟩)
    have hes := pick_spec (b:=d) w (fun _ hz => wins_unique hf hJ hg hz w)
    change app M.mem F U (pick d (winsValue Q K P f J g U)) at hex
    rw [hes] at hex
    exact ⟨U,hU,hex⟩

/-- The upstream full graph is produced, not a hypothesis of either
positive uncountable case. The receiver below is the authentic graph quotient. -/
private theorem actualWindowTernary (ad : AD M)
    (hQ : (IU633FO.model M).quotient M.omega M.empty (1 : N M).v Q)
    (k : (IU633FO.model M).ordinal K) (unc : M.mem M.omega K)
    {f : M.obj} (h : OpenWindowRule3 K P f)
    (rect : ∀ A, (IU633FO.model M).full (IU633FO.cart M Q K) A →
      ∃ T, (IU633FO.model M).retained Q K A P T) :
    hits M.mem (IU633FO.cart M Q K) (fun p => M.mem p (IU633FO.cart M Q K)) := by
  have qs := (IU633FO.quotient_iff Q).mp hQ
  obtain ⟨g,hg,onto,_⟩ := supportGraphBijection qs
  have q0 : M.mem (IU633FO.cls (view M M.empty)) Q := (qs _).mpr ⟨_,rfl⟩
  have k0 : M.mem M.empty K := (k.1 _ unc).1 _ M.infinity.1.1
  exact windowSuffices h q0 k0 hg onto
    (ternary_hits_of_bijection hg onto (fixedJ M ad).2) rect

/-- Printed countable-cofinality positive direction (κ>ω, n=3),
for the actual arbitrary fixed partition into bounded intervals. -/
theorem printed_open_window_three (ad : AD M)
    (hQ : (IU633FO.model M).quotient M.omega M.empty (1 : N M).v Q)
    (k : (IU633FO.model M).ordinal K) (unc : M.mem M.omega K)
    (initial : ∀ a, M.mem a K → ¬ (IU633FO.model M).full K a)
    (cf : (IU633FO.model M).omegaCofinal M.omega K)
    (part : (IU633FO.model M).partition M.omega K P)
    {f : M.obj} (h : OpenWindowRule3 K P f) :
    hits M.mem (IU633FO.cart M Q K) (fun p => M.mem p (IU633FO.cart M Q K)) :=
  actualWindowTernary ad hQ k unc h
    (fun A a => IU633FO.interval_recipient (A:=A) ad hQ k unc initial a cf P part)

/-- The n=3 sufficiency when one full rectangle exists because
the uncountable κ has uncountable cofinality. The window is all of κ. -/
theorem printed_single_window_three (ad : AD M)
    (hQ : (IU633FO.model M).quotient M.omega M.empty (1 : N M).v Q)
    (k : (IU633FO.model M).ordinal K) (unc : M.mem M.omega K)
    (initial : ∀ a, M.mem a K → ¬ (IU633FO.model M).full K a)
    (cf : ¬ (IU633FO.model M).omegaCofinal M.omega K)
    {f : M.obj} (h : OpenWindowRule3 K (M.pair K K) f) :
    hits M.mem (IU633FO.cart M Q K) (fun p => M.mem p (IU633FO.cart M Q K)) := by
  apply actualWindowTernary ad hQ k unc h
  intro _A ha
  obtain ⟨R,B,hR,hB,rect⟩ := (IU633FO.printed_rectangles_6_3_3 ad hQ k unc initial ha).2.1 cf
  exact ⟨B,hB,fun _ _ _ => ⟨R,hR,fun q t hq ht _ =>
    rect _ ((IU633FO.cart_spec _ _ _).mpr ⟨q,t,rfl,hq,ht⟩)⟩⟩

end InvariantsUniversality.Chapter6.InternalJ
