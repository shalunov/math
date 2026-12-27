import IU13BLCoordinates

/-! Full elementarity for the sets of all interpretations of a transitive
family of names and its image. Both sets live in the original extension. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {n W U R S A B D i j p s X N : M.obj}
open IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU13B1.SmallNames Emb.Eval
variable {P : IU11121.Forcing.Order M.toSets} (C : Presentation P)
    {G : Set M.obj} (g : Generic P G)
    {Q : IU11121.Forcing.Order M.toSets} (L : Presentation Q)
    {Z : Set M.obj} (z : Generic Q Z)
    {T Y K F V D' : (extension L z).obj}
    {θ H J r k : M.obj}
variable {F' Y' U' Z' J' : (extension L z).obj}

def TruthAlgebra (M : ZFCModel.{0}) (X Y j : M.obj) :=
  M.Map j X Y ∧ M.InjOn j X ∧ ∀ n, M.mem n M.omega → ∀ U V,
    codes M n X U → codes M n Y V → ∃ O, Closed M n X Y U V O ∧
    ∀ D E, M.atPair O D E →
    ∀ s t, M.mem s U → M.mem t V →
      (∀ i, M.mem i n → M.app t i = M.app j (M.app s i)) → (M.mem s D ↔ M.mem t E)

theorem TruthAlgebra.elementary (h : TruthAlgebra M X N J) : Elementary M X N J := by
  refine ⟨h.1,h.2.1,?_⟩
  intro n hn u v h₁ h₂ d e g
  obtain ⟨O,k,r⟩ := h.2.2 _ hn _ _ h₁ h₂
  exact r _ _ (g O k)

include g in
theorem truth_algebra (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H)
    (tn : M.isTrans N) (a : Elementary M (M.app H θ) N J)
    (md : M.mem C.carrier (M.app H θ)) (mr : M.mem C.edges (M.app H θ))
    (fr : M.app J C.edges = C.edges) (fix : ∀ p, P.valid p → M.app J p = p)
    (om : M.mem M.omega (M.app H θ)) (fo : ∀ i, M.mem i M.omega → M.app J i = i)
    (mw : M.mem W (M.app H θ)) (tw : M.isTrans W) (ne : ∃ x, M.mem x W)
    (tf : Trace (base L z) G T)
    (w : World (extension L z) T (check L z W) Y)
    (w' : World (extension L z) T (check L z (M.app J W)) Y')
    (ov : OnValues (base L z) T W J J') (inj : (extension L z).InjOn J' Y)
    (m : (extension L z).Map J' Y Y') : TruthAlgebra (extension L z) Y Y' J' := by
  let e := base L z
  have tx := h.trans o (at_top _ _)
  obtain ⟨S,c,b⟩ := complete_rows C tw
  have ms := triples_mem o lim h md mw b
  refine ⟨m,inj,?_⟩
  intro r hr F F' v v'
  change (extension L z).mem r (e.j M.omega) at hr
  obtain ⟨n,hn,rfl⟩ := (e.members _ _).mp hr
  have mn := tx _ om _ hn
  have fi (i) (hi : M.mem i n) := fo _ (M.omega_ord.1 _ hn _ hi)
  obtain ⟨U,u⟩ := M.map_space n W
  have tu := actual_tuples u ne
  have mu := rank_tuples o lim h mn mw u
  have ft := has_tables o lim h md mu
  obtain ⟨O,cl,interp⟩ := closed C g L z tx tn a mr fr mn (fo _ hn) fi mw tw mu tu ft ms c
    tf w w' v v'
  refine ⟨O,cl,?_⟩
  intro K K' gen t t' k k' eq
  obtain ⟨A,ma,d,d'⟩ := (interp _ _).mp gen
  obtain ⟨s,hs,q⟩ := finite_tuple tu w ((v _).mp k) hr
  have s' := (a.mem_iff (tx _ mu _ hs) mu).mpr hs
  have q' := read_pair tx tn a mn (fo _ hn) fi mw mu tu ov hs q eq
  refine (d.2 _ _ hs k q).trans (Iff.trans ?_ (d'.2 _ _ s' k' q').symm)
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  have vp := g.valid _ hp
  have l := edge_iff tx tn a ma (tx _ md _ ((C.valid _).mpr vp)) (tx _ mu _ hs)
  rwa [fix p vp] at l

end IU13B1.Large.Lift
