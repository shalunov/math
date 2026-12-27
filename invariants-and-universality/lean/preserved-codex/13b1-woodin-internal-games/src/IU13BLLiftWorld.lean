import IU13BLRestrict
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

include g in
theorem lift_world (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H)
    (tn : M.isTrans N) (a : Elementary M (M.app H θ) N J)
    (md : M.mem C.carrier (M.app H θ)) (mr : M.mem C.edges (M.app H θ))
    (fr : M.app J C.edges = C.edges) (fix : ∀ p, P.valid p → M.app J p = p)
    (om : M.mem M.omega (M.app H θ)) (fo : ∀ i, M.mem i M.omega → M.app J i = i)
    (mw : M.mem W (M.app H θ)) (tw : M.isTrans W) (ne : ∃ x, M.mem x W)
    (tf : Trace (base L z) G T)
    (pair : Paired L z T (M.app H θ) N J U' Z' J')
    (am : AtomicMap (extension L z) U' Z' J') :
    let E := extension L z
    ∃ B D k, World E T (check L z W) B ∧ World E T (check L z (M.app J W)) D ∧
      E.isTrans B ∧ E.isTrans D ∧ TruthAlgebra E B D k ∧
      ∀ x, E.mem x B → E.app k x = E.app J' x := by
  intro E
  let e := base L z
  have tx := h.trans o (at_top _ _)
  obtain ⟨B,w⟩ := range_of_values E (check L z W) T
  obtain ⟨D,w'⟩ := range_of_values E (check L z (M.app J W)) T
  have tb := World.trans w (trans_image e tw)
  have td := World.trans w' (trans_image e (a.map_trans tn mw tw))
  have ov := on_values L z tx tn a pair am.1
  have s : E.sub B U' := by
    intro y hy
    obtain ⟨x,hx,v⟩ := (w _).mp hy
    exact (pair.2.2.1 _).mpr ⟨_,sub_image e (tx _ mw) x hx,v⟩
  have sub (y) (hy : E.mem y B) : E.mem (E.app J' y) D := by
    obtain ⟨x,hx,v⟩ := (w _).mp hy
    obtain ⟨u,hu,rfl⟩ := (e.members _ _).mp hx
    have mx := tx _ mw _ hu
    exact (w' _).mpr ⟨_,(e.mem _ _).mpr ((a.mem_iff mx mw).mpr hu),ov _ mx _ v⟩
  obtain ⟨k,m,i,eq⟩ := restrict_map am.1 am.2.1 s sub
  refine ⟨B,D,k,w,w',tb,td,truth_algebra C g L z o lim h tn a md mr fr fix om fo mw tw ne
    tf w w' ?_ i m,eq⟩
  intro x hx y v
  rw [eq y ((w y).mpr ⟨_,(e.mem _ _).mpr hx,v⟩)]
  exact ov _ (tx _ mw _ hx) _ v

end IU13B1.Large.Lift
