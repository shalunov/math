import NormDirectSum1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D G : GroupCode M) {Q R f g w P a Z σ τ d u x y : M.obj}

theorem NormSpace.scale_unit (n : NormSpace G Q R f g w σ d) (hu : M.mem u R) :
    joinVal M σ u G.id = G.id := by
  have hx := n.action.mem G hu G.unit_mem
  have k := n.laws.dist _ _ _ hu G.unit_mem G.unit_mem
  rw [(show G.prod G.id G.id = G.id from (G.unit_law _ G.unit_mem).1)] at k
  let b := joinVal M σ u G.id
  have h : G.prod (G.inverse b) b = G.id := (G.inv_law _ hx).1
  have v : G.prod (G.prod (G.inverse b) b) b = G.prod (G.inverse b) (G.prod b b) :=
    G.assoc _ _ _ (inverse_mem G hx) hx hx
  change b = G.prod b b at k
  rw [← k,h] at v
  exact (show G.prod G.id b = b from (G.unit_law _ hx).1).symm.trans v

def ScaleAt (M : ZFCModel.{0}) (i u x y : M.obj) :=
  ∃ A m j v b σ d, Components M i A m j v b ∧ b = M.ordered σ d ∧ Mult M σ u x y

theorem scale_at (s : Action G R σ) (hu : M.mem u R) (hx : M.mem x G.carrier) :
    ScaleAt M (recordAt G σ d) u x y ↔ joinVal M σ u x = y := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,h,rfl,m⟩
    obtain ⟨rfl,rfl,rfl,rfl,e⟩ := tuple_inj (components_iff.mp h)
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    exact (s.read G hu hx).mp m
  · exact fun h => ⟨G.carrier,G.mul,G.id,G.inv,_,σ,d,components_iff.mpr rfl,rfl,(s.read G hu hx).mpr h⟩

def ScalesRecords (R Z τ : M.obj) :=
  Action D R τ ∧ ∀ u x, M.mem u R → M.mem x D.carrier →
    ∀ (J : GroupCode M) ρ b, M.mem (recordAt J ρ b) Z →
      M.app (joinVal M τ u x) (recordAt J ρ b) = joinVal M ρ u (M.app x (recordAt J ρ b))

def ScalarRow (M : ZFCModel.{0}) (u x y : M.obj) :=
  ∀ i b c, M.atPair x i b → M.atPair y i c → ScaleAt M i u b c

theorem direct_action (r : Records M Q R f g w P a Z) (s : Restricted D M.K Z) :
    ∃ τ, ScalesRecords D R Z τ := by
  obtain ⟨B,k⟩ := M.cartesian R D.carrier
  obtain ⟨_,l⟩ := M.relate B D.carrier (M.env Z)
    (fun v => ∃ u x, v 0 = M.ordered u x ∧ ScalarRow M u x (v 1))
    (by unfold ScalarRow ScaleAt Components Mult; sets16410)
  obtain ⟨τ,m,t⟩ := ZFCModel.select l (fun i hi => by
    obtain ⟨u,x,hu,hx,rfl⟩ := (k _).mp hi
    obtain ⟨mx,vx,A,h,v⟩ := (s.sections _).mp hx
    obtain ⟨_,c⟩ := M.relate Z M.K (push x (M.env u))
      (fun b => ∀ y, M.atPair (b 2) (b 0) y → ScaleAt M (b 0) (b 3) y (b 1))
      (by unfold ScaleAt Components Mult; sets16410)
    obtain ⟨y,hy,z⟩ := r.assemble s.sections c h (fun J d j => by
      obtain ⟨ρ,b,rfl,_,n,_⟩ := r.parts J j
      refine ⟨_,n.action.mem J hu (vx _ _ j),?_,?_⟩
      · intro no
        rw [v _ _ j no,n.scale_unit J hu]
      intro b' p'
      rw [← map_at mx p']
      exact (scale_at J n.action hu (vx _ _ j)).mpr rfl)
    exact ⟨y,hy,u,x,rfl,fun _ _ _ h' y' => z _ _ y' _ h'⟩)
  refine ⟨τ,⟨B,k,m⟩,?_⟩
  intro u x hu hx J ρ b j
  obtain ⟨_,_,eq,h⟩ := t _ (prod_hit k hu hx)
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  have p := (s.sections _).mp hx
  have q := (s.sections _).mp (m.2 _ (prod_hit k hu hx)).1
  exact ((scale_at J ((r.read J).mp j).2.1.action hu (p.2.1 _ _ j)).mp
    (h _ _ _ (p.1.2 _ j).2 (q.1.2 _ j).2)).symm

end IU1796.History
