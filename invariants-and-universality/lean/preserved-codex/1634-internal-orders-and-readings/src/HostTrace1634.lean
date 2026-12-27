import FirstProjection1634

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
/- The ground relation recording the off-diagonal edges of the
stage-zero graph in conditions of the full order. -/
variable {A : Type (u+1)} {e : Env M A} {p x : A → ZFSet.{u}} (U : Space M)

def splitTest {f : A → ZFSet.{u} → ZFSet.{u} → Prop} (hp : Slot e p)
    (test : Test e.more.more (fun w => f w.2.2 w.2.1 w.1)) :
    Test e (fun w => ∃ a ∈ M, ∃ b ∈ M, p w = pair a b ∧ f w a b) :=
  Test.ex (Test.ex ((Test.pairIs U Slot.new.up Slot.new hp.up.up).and test))

def pickEdge (M x p : ZFSet.{u}) :=
  ∃ u ∈ M, ∃ d ∈ M, p = pair u d ∧
    ∃ g ∈ M, ∃ r ∈ M, d = pair g r ∧
      ∃ v ∈ M, ∃ E ∈ M, g = pair v E ∧ x ∈ E

def Edge (M x p : ZFSet.{u}) :=
  (∃ a ∈ M, ∃ b ∈ M, x = pair a b ∧ a ≠ b) ∧ pickEdge M x p

def edgeTest (hx : Slot e x) (hp : Slot e p) : Test e (fun w => Edge M (x w) (p w)) :=
  (Test.ex (Test.ex ((Test.pairIs U Slot.new.up Slot.new hx.up.up).and
    (Test.eq Slot.new.up Slot.new).not))).and
  (Test.ex (Test.ex ((Test.pairIs U Slot.new.up Slot.new hp.up.up).and
    (Test.ex (Test.ex ((Test.pairIs U Slot.new.up Slot.new Slot.new.up.up).and
      (Test.ex (Test.ex ((Test.pairIs U Slot.new.up Slot.new Slot.new.up.up.up).and
        (Test.mem hx.up.up.up.up.up.up Slot.new))))))))))

variable {P R : InternalForcing M} {S V K O H : ZFSet.{u}}

def edgeTrace (P : InternalForcing M) (V : ZFSet.{u}) :=
  relation (prod V V) P.carrier (Edge M)

include U in
theorem trace_ground (P : InternalForcing M) (hv : V ∈ M) : edgeTrace P V ∈ M :=
  relation_mem U (U.prod hv hv) P.carrier_mem (two hv hv)
    (edgeTest U Slot.new.up Slot.new)

include U in
theorem edge_iff {a b t d r E : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M)
    (ht : t ∈ M) (hd : d ∈ M) (hr : r ∈ M) (he : E ∈ M) :
    Edge M (pair a b) (pair t (pair (pair d E) r)) ↔ a ≠ b ∧ pair a b ∈ E := by
  constructor
  · rintro ⟨⟨x,_,y,_,ex,ne⟩,u,_,q,_,eu,g,_,s,_,eg,v,_,f,_,ev,k⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ex
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eu
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eg
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ev
    exact ⟨ne,k⟩
  rintro ⟨ne,k⟩
  have h := U.pairing hd he
  exact ⟨⟨_,ha,_,hb,rfl,ne⟩,_,ht,_,U.pairing h hr,rfl,_,h,_,hr,rfl,_,hd,_,he,rfl,k⟩

theorem stage_symmetric (B : GroundZF M) (h : IsStage P S V K O H R)
    (hv : V ∈ M) (p : R.Conditions) {a b} (ha : a ∈ V) (hb : b ∈ V)
    (k : Edge M (pair a b) p.val) : a ≠ b ∧ Edge M (pair b a) p.val := by
  let W := ground_space P B
  obtain ⟨t,ht,g,⟨d,hd,E,he,rfl,_,_,sub,f⟩,r,hr,e,_⟩ := (h.cond _).mp p.property
  rw [e,edge_iff W (W.down hv ha) (W.down hv hb) (W.down P.carrier_mem ht) hd hr.1 he] at k
  rw [e,edge_iff W (W.down hv hb) (W.down hv ha) (W.down P.carrier_mem ht) hd hr.1 he]
  obtain ⟨xa,xb⟩ := pair_mem_prod.mp (sub k.2)
  exact ⟨k.1,k.1.symm,(f a xa).2 b xb k.2⟩

def ActualHost (R : InternalForcing M) (V σ : ZFSet.{u}) :=
  Reads R (prod V V) (edgeTrace R V) σ ∧
    ∀ {G : Set R.Conditions}, Generic R G → Simple V (val R G σ)

theorem stage_host (B : GroundZF M) (h : IsStage P S V K O H R)
    (hv : V ∈ M) : ∃ σ, ActualHost R V σ := by
  let W := ground_space R B
  obtain ⟨σ,hσ⟩ := read_set R B (W.prod hv hv) (trace_ground W R hv)
  refine ⟨σ,hσ,fun {G} g => ⟨fun x hx => mem_prod.mp (((hσ.2.2 g x).mp hx).1),?_⟩⟩
  have change (a) (ha : a ∈ V) (b) (hb : b ∈ V) (he : pair a b ∈ val R G σ) :
      a ≠ b ∧ pair b a ∈ val R G σ := by
    obtain ⟨_,p,hp,k⟩ := (hσ.2.2 g _).mp he
    obtain ⟨ne,s⟩ := stage_symmetric B h hv p ha hb (rel_mem.mp k).2.2
    have t := pair_mem_prod.mpr ⟨hb,ha⟩
    exact ⟨ne,(hσ.2.2 g _).mpr ⟨t,p,hp,rel_mem.mpr ⟨t,p.property,s⟩⟩⟩
  exact fun x hx => ⟨fun r => (change x hx x hx r).1 rfl,fun y hy =>
    ⟨fun r => (change x hx y hy r).2,fun r => (change y hy x hx r).2⟩⟩

end IU1634.Internal
