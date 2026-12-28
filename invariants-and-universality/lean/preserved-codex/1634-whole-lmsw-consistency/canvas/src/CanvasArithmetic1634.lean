import CanvasChain1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace System
variable {g : System V}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}

abbrev blank (V : ZFCModel.{0}) := tile V V.empty V.empty V.empty V.empty

theorem high (g : System V) : Top g.full (blank V) := by
  have b : Region V V.empty g.T :=
    ⟨fun _ h => (V.laws.empty_spec _ h).elim,sub_bound fun _ h => (V.laws.empty_spec _ h).elim⟩
  refine ⟨g.top _ b,fun _ h => ⟨h,g.top _ b,?_⟩⟩
  change Strong V _ _
  simp only [Strong,blank,tile,stages,vertices,π₀_pair,π₁_pair]
  exact ⟨fun _ h => (V.laws.empty_spec _ h).elim,fun _ h => (V.laws.empty_spec _ h).elim,
    fun _ _ h => (V.laws.empty_spec _ h).elim,fun _ _ h => (V.laws.empty_spec _ h).elim⟩

theorem countable (n : IU16410.CountableModel V) (e : Coded V P) (u : Generic P G)
    (o : V.obj) (z : (carrier e u o).ZFC) : IU16410.CountableModel (model _ _ _ z) := by
  obtain ⟨f,s⟩ := n
  exact ⟨u.name ∘ f,Function.Surjective.comp (g:=u.name) (readback u).2.1 s⟩

theorem generic (n : IU16410.CountableModel V) (hp : P.valid p) :
    ∃ G, Nonempty (Generic P G) ∧ p ∈ G := by
  obtain ⟨s,h⟩ := synchronized_filters (P:=P) (Q:=P) n ⟨p,hp⟩ ⟨p,hp⟩
  exact ⟨s.F,⟨s.left⟩,((s.factor _ _).mp h).1⟩

theorem power_lift (e : Coded V P) (u : Generic P G) (h : o ∈ G)
    (z : (carrier e u o).ZFC) (j : V.AtMost T (V.power k)) :
    (carrier e u o).AtMost (inc u o T) ((carrier e u o).power (inc u o k)) := by
  let E := model e u o z
  apply IU16410.ZFCModel.trans (M:=E) (bound_inc e u h j) (sub_bound ?_)
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (inc_members u h _ _).mp hx
  apply (E.laws.power_spec _ _).mpr
  intro y hy
  obtain ⟨b,hb,rfl⟩ := (inc_members u h _ _).mp hy
  exact (inc_mem e u h _ _).mpr ((V.laws.power_spec _ _).mp ha _ hb)

def Arithmetic (V : ZFCModel.{0}) (T : V.obj) :=
  V.Next V.omegaTwo T ∧ V.Equinum (V.power V.omega) V.omegaOne ∧
    V.CountablePower V.omegaTwo ∧ V.Equinum (V.power V.omegaOne) T ∧ V.Equinum (V.power V.omegaTwo) T

theorem arithmetic (u : Generic g.full G) (h : o ∈ G) :
    Arithmetic (model _ _ _ (g.axioms u h)) (inc u o g.T) := by
  let c := g.coded V.omegaTwo
  have z := g.axioms u h
  let E := model c u o z
  obtain ⟨n,ch,k,a,b,_⟩ := g.prepared
  have l := product_upper c (unit_code V) _ (singleBox _) (g.closed _) (unit_ccc V) g.high
    (omegaInf V) (inf_one V) ch (unit_size V (inf_one V)) _ h z
  have i := higher (inf_two V) n
  have t := n.1.1.1 _ n.2.1
  have d := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1
  have m := chain_power c g.chain (inf_one V) i (sub_bound (fun _ r => t _ (d _ r)))
    (V.refl_bound _) a (g.small _) _ h z
  have w : Chain g.full V.omegaTwo :=
    fun X s => IU16410.ZFCModel.trans (g.chain X s) (sub_bound d)
  have v := chain_power c w (inf_two V) i (sub_bound t) (V.refl_bound _) b (g.small _) _ h z
  exact ⟨g.third u h,antisymm (M:=E) l (cantor_lower E),count_power_lift c (g.closed _) _ h k,
    antisymm (M:=E) m (power_lift c _ h z (sym_bound a)),
    antisymm (M:=E) v (power_lift c _ h z (sym_bound b))⟩
end System
end Canvas
end
end IU1634.Native
