import PairOrder1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative

/- Every actual ground name yields a relation of decided entries in
the ground. No function or universality premise is needed for this step. -/
variable (P : InternalForcing M) (B : GroundZF M) {V σ : ZFSet.{u}}

def Query (P : InternalForcing M) (σ x : ZFSet.{u}) :=
  push (checkName P x) (fun _ => σ)

include B in
theorem query_names (hs : σ ∈ M) (hn : HereditaryName P σ) {x : ZFSet.{u}} (hx : x ∈ M) :
    Names P (Query P σ x) :=
  Names.more (w := fun _ => σ) (fun _ => ⟨hs,hn⟩)
    (checkName_mem P (B.basic.checkFragment P) hx) (hereditary_checkName P x)

def Decision (P : InternalForcing M) (σ V f : ZFSet.{u}) :=
  ∀ (p : P.Conditions) t a, pair (pair p.val t) a ∈ f ↔
    t ∈ prod V V ∧ a ∈ V ∧ Force P p (Query P σ (pair t a)) (.mem 0 1)

def Finds (P : InternalForcing M) (σ F z : ZFSet.{u}) :=
  ∃ w ∈ M, ∃ a ∈ M, z = pair w a ∧ ∃ p ∈ M, ∃ t ∈ M, w = pair p t ∧
    ∃ x ∈ M, x = pair t a ∧ ∃ y ∈ M, pair x y ∈ F ∧
      DecisionFormula.Member M P.carrier P.orderCode p y σ

include B in
theorem decision_exists (hv : V ∈ M) (hs : σ ∈ M) : ∃ f ∈ M, Decision P σ V f := by
  let u := ground_space P B
  have m := u.prod hv hv
  have b := B.basic.checkFragment P
  obtain ⟨F,hF,h⟩ := checkGraph P b (u.prod m hv)
  have cor := CheckFormula.correct P b.toGroundBase h.1
  have allX := (CheckFormula.entry P cor (CheckFormula.canonical P b.toGroundBase h)).2.2
  have df : Defin M (Param M) (Finds P σ F) :=
    .ex (.ex (.conj (.pairIs (More.old More.new) More.new (More.old (More.old Param.arg)))
      (.ex (.ex (.conj (.pairIs (More.old More.new) More.new (More.old (More.old (More.old More.new))))
        (.ex (.conj (.pairIs (More.old More.new) (More.old (More.old (More.old More.new))) More.new)
          (.ex (.conj (.edge (More.old More.new) More.new
            (More.old (More.old (More.old (More.old (More.old (More.old (Param.const hF))))))))
            (.fm (More.old (More.old (More.old (More.old (More.old (More.old (Param.const P.carrier_mem)))))))
              (More.old (More.old (More.old (More.old (More.old (More.old (Param.const P.order_mem)))))))
              (More.old (More.old (More.old More.new))) More.new
              (.old (.old (.old (.old (.old (.old (.const hs)))))))))))))))))
  obtain ⟨f,hf,k⟩ := cut P B (u.prod (u.prod P.carrier_mem m) hv) df
  refine ⟨f,hf,fun p t a => ?_⟩
  rw [k,pair_mem_prod,pair_mem_prod]
  constructor
  · rintro ⟨⟨⟨_,ht⟩,ha⟩,w,_,a',_,e,p',_,t',_,e',x,_,ex,y,_,ey,d⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e'
    subst x
    rw [(CheckFormula.entry P cor ey).1] at d
    exact ⟨ht,ha,d⟩
  rintro ⟨ht,ha,d⟩
  have hp := u.down P.carrier_mem p.property
  have ht' := u.down m ht
  have ha' := u.down hv ha
  have hy := allX _ (pair_mem_prod.mpr ⟨ht,ha⟩)
  exact ⟨⟨⟨p.property,ht⟩,ha⟩,_,u.pairing hp ht',_,ha',rfl,_,hp,_,ht',rfl,
    _,u.pairing ht' ha',rfl,_,(CheckFormula.entry P cor hy).2.1,hy,d⟩



variable {P} {f : ZFSet.{u}}

include B in
theorem Decision.stable (h : Decision P σ V f) (hv : V ∈ M)
    (hs : σ ∈ M) (hn : HereditaryName P σ) : Stable P f := by
  intro q p le t a d
  obtain ⟨ht,ha,k⟩ := (h p t a).mp d
  let u := ground_space P B
  have x := u.pairing (u.down (u.prod hv hv) ht) (u.down hv ha)
  exact (h q t a).mpr ⟨ht,ha,force_mono B _ (query_names P B hs hn x) le k⟩

include B in
theorem Decision.read (h : Decision P σ V f) (hv : V ∈ M)
    (hs : σ ∈ M) (hn : HereditaryName P σ)
    {G : Set P.Conditions} (g : Generic P G) {t a} (ht : t ∈ prod V V) (ha : a ∈ V) :
    pair t a ∈ val P G σ ↔ ∃ p ∈ G, pair (pair p.val t) a ∈ f := by
  let u := ground_space P B
  have x := u.pairing (u.down (u.prod hv hv) ht) (u.down hv ha)
  have k : val P G (checkName P (pair t a)) ∈ val P G σ ↔
      ∃ p ∈ G, Force P p (Query P σ (pair t a)) (.mem 0 1) :=
    forcing_truth B g (.mem 0 1) (query_names P B hs hn x)
  rw [val_checkName P G g.nonempty] at k
  rw [k]
  exact ⟨fun ⟨p,hp,d⟩ => ⟨p,hp,(h p _ _).mpr ⟨ht,ha,d⟩⟩,
    fun ⟨p,hp,d⟩ => ⟨p,hp,((h p _ _).mp d).2.2⟩⟩

include B in
theorem Decision.sound (h : Decision P σ V f) (hv : V ∈ M)
    (hs : σ ∈ M) (hn : HereditaryName P σ)
    {G : Set P.Conditions} (g : Generic P G) {p : P.Conditions} (hp : p ∈ G) {t a}
    (d : pair (pair p.val t) a ∈ f) : pair t a ∈ val P G σ := by
  obtain ⟨ht,ha,_⟩ := (h p _ _).mp d
  exact (h.read B hv hs hn g ht ha).mpr ⟨p,hp,d⟩


end IU1634.Internal
