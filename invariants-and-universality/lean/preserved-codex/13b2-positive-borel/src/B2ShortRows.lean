import B2ShortSupport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}

def shortComposite (V : ZFCModel.{0}) (p h q : V.obj) :=
  ∀ t, V.mem t q ↔ ∃ x y z, t = V.ordered x z ∧ V.atPair p x y ∧ V.atPair h y z

theorem shortComposite.exists_graph (x : V.Map f n X) (h : V.Map H X J)
    (w : V.mem n V.omega) (p : V.Product V.omega J P) :
    ∃ q, V.mem q (V.power P) ∧ shortComposite V f H q := by
  obtain ⟨P',r⟩ := V.cartesian n J
  obtain ⟨q,m,_,e⟩ := internal_compose_graph x h r
  refine ⟨q,(V.laws.power_spec _ _).mpr ?_,?_⟩
  · intro t v
    obtain ⟨k,u,rfl⟩ := m.1 _ v
    exact (product_entry p _ _).mpr ⟨V.omega_ord.1 _ w _ u,(m.2 _ u).1⟩
  intro t
  constructor
  · intro v
    obtain ⟨k,u,rfl⟩ := m.1 _ v
    obtain ⟨y,a,b⟩ := (e _ _).mp (m.2 _ u).2
    exact ⟨k,y,_,rfl,a,b⟩
  rintro ⟨k,y,z,rfl,a,b⟩
  exact (e _ _).mpr ⟨y,a,b⟩

theorem shortComposite.unique (a : shortComposite V f H q) (b : shortComposite V f H p) :
    q = p := V.laws.ext _ _ fun t => (a t).trans (b t).symm

theorem shortPlace.rows (h : shortPlace V X J i j H) (s : V.sub j U)
    (w : V.Map L V.omega V.omega) (r : V.Map F V.omega D)
    (t : ∀ n, V.mem n V.omega → risingTuple V (V.app L n) X (V.app F n)) :
    ∃ P R, V.Product V.omega J P ∧ V.Map R V.omega (V.power P) ∧
      ∀ n, V.mem n V.omega → shortRealizes V (V.app L n) (V.app F n) H (V.app R n) ∧
        sharpEMFrameLater V U (fun x => V.mem x J ∧ V.mem x j) i (V.app L n) (V.app R n) := by
  obtain ⟨P,p⟩ := V.cartesian V.omega J
  obtain ⟨_,u⟩ := V.relate V.omega (V.power P) (push F (V.env H))
    (fun s => ∃ f, V.atPair (s 2) (s 0) f ∧ shortComposite V f (s 3) (s 1))
    (by unfold shortComposite; sets16410)
  change V.Rel V.omega (V.power P) _ (fun n q => ∃ f, V.atPair F n f ∧ shortComposite V f H q) at u
  obtain ⟨R,m,a⟩ := select u (by
    intro n b
    obtain ⟨q,c,d⟩ := shortComposite.exists_graph (t _ b).1 h.map (w.2 _ b).1 p
    exact ⟨q,c,_,(r.2 _ b).2,d⟩)
  refine ⟨P,R,p,m,?_⟩
  intro n b
  obtain ⟨v,d,e⟩ := a n b
  rw [← map_at r d] at e
  obtain ⟨z,q,k⟩ := h.transport s (t n b)
  have c : shortComposite V (V.app F n) H z := by
    intro x
    constructor
    · intro y
      obtain ⟨l,j,rfl⟩ := k.1.1 _ y
      have o := (t _ b).1.2 _ j
      exact ⟨l,_,_,rfl,o.2,(q _ j).symm ▸ (h.map.2 _ o.1).2⟩
    rintro ⟨l,y,z',rfl,o,v⟩
    have j := (pair_domain (t _ b).1 o).1
    have a : V.app z l = z' := (q _ j).trans (by rw [map_at (t _ b).1 o,map_at h.map v])
    exact a ▸ (k.1.2 _ j).2
  rw [e.unique c]
  exact ⟨q,k⟩

end IU13B2.Dyadic.InternalTree.Loom
