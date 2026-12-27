import PowerSeparation1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f g w P a Z T U p L i x y b : M.obj} (D G : GroupCode M)

def PowerAt (M : ZFCModel.{0}) (P z x b : M.obj) :=
  ∃ A m i v k σ d y, Components M z A m i v k ∧ k = M.ordered σ d ∧
    M.atPair d x y ∧ M.atPair P y b

theorem power_at (e : Exponent M Q R T U p f P)
    {σ d} (n : M.Map d G.carrier R) (hx : M.mem x G.carrier) :
    PowerAt M P (recordAt G σ d) x b ↔ M.app P (M.app d x) = b := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,h,rfl,j,k⟩
    obtain ⟨rfl,rfl,rfl,rfl,v⟩ := tuple_inj (components_iff.mp h)
    obtain ⟨rfl,rfl⟩ := ordered_inj v
    rw [map_at n j,map_at e.map k]
  · rintro rfl
    exact ⟨G.carrier,G.mul,G.id,G.inv,_,σ,d,_,components_iff.mpr rfl,rfl,
      (n.2 _ hx).2,(e.map.2 _ (n.2 _ hx).1).2⟩

structure MomentRows (R Z P L : M.obj) : Prop where
  table : ∃ B, (∀ h, M.mem h B ↔ M.Map h Z R) ∧ M.Map L D.carrier B
  read : ∀ x, M.mem x D.carrier → ∀ (G : GroupCode M) σ d, M.mem (recordAt G σ d) Z →
    M.app (M.app L x) (recordAt G σ d) = M.app P (M.app d (M.app x (recordAt G σ d)))

theorem MomentRows.map (m : MomentRows D R Z P L) (hx : M.mem x D.carrier) :
    M.Map (M.app L x) Z R := by
  obtain ⟨_,b,j⟩ := m.table
  exact (b _).mp (j.2 _ hx).1

theorem coordinate_powers (r : Records M Q R f g w P a Z) (s : Restricted D M.K Z)
    (e : Exponent M Q R T U p f P) : ∃ L, MomentRows D R Z P L := by
  obtain ⟨B,u⟩ := M.map_space Z R
  obtain ⟨_,t⟩ := M.relate D.carrier B (M.env P)
    (fun v => ∀ j x b, M.atPair (v 0) j x → M.atPair (v 1) j b → PowerAt M (v 2) j x b)
    (by unfold PowerAt Components; sets16410)
  obtain ⟨L,m,c⟩ := ZFCModel.select t (fun x hx => by
    obtain ⟨mx,j,_⟩ := (s.sections _).mp hx
    obtain ⟨_,b⟩ := M.relate Z R (push P (M.env x))
      (fun v => ∀ y, M.atPair (v 3) (v 0) y → PowerAt M (v 2) (v 0) y (v 1))
      (by unfold PowerAt Components; sets16410)
    obtain ⟨y,v,q⟩ := ZFCModel.select b (fun z hz => by
      obtain ⟨G,σ,d,rfl,_,n,_⟩ := (r _).mp hz
      have o := j _ _ hz
      refine ⟨_,(e.map.2 _ (n.norm.norm.2 _ o).1).1,?_⟩
      intro l h
      rw [← map_at mx h]
      exact (power_at G e n.norm.norm o).mpr rfl)
    refine ⟨y,(u _).mpr v,?_⟩
    intro z h b' i' j'
    rw [← map_at v j']
    exact q _ (pair_domain mx i').1 _ i')
  refine ⟨L,⟨B,u,m⟩,?_⟩
  intro x hx J τ d hz
  have k := (s.sections _).mp hx
  have n := ((r.read J).mp hz).2.1
  have v := (u _).mp (m.2 _ hx).1
  exact ((power_at J e n.norm.norm (k.2.1 _ _ hz)).mp
    (c _ hx _ _ _ (k.1.2 _ hz).2 (v.2 _ hz).2)).symm

end IU1796.History
