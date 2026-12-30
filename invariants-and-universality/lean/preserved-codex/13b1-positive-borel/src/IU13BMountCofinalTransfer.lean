import IU13BMountCofinalChart
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

theorem NoCofinalMap.image (c : NoCofinalMap M Y V α)
    (e : Elementary M Y X σ) (ty : M.isTrans Y) (tx : M.isTrans X)
    (vy : M.mem V Y) (ay : M.mem α Y) : NoCofinalMap M X (M.app σ V) (M.app σ α) := by
  have g := graphIn_adm M 3 5 6 (by decide) (by decide) (by decide)
  have t := (g.and ((equal M 4 6).or (member M 4 6))).some 6
  have a := ((member M 4 1).imp (((member M 5 0).and t).some 5)).all 4
  have lift := e.transfer3 (((mapInRank_adm M).imp a.neg).all 3) vy ay ay
  intro f fx m co
  have vx := (e.1.2 _ vy).1
  have ax := (e.1.2 _ ay).1
  apply lift.mp _ f fx ((mapInRank_iff tx vx ax fx).mpr m)
  · intro z _ za
    obtain ⟨i,iv,b⟩ := co _ za
    have ix := tx _ vx _ iv
    have yx := tx _ ax _ (m.2 _ iv).1
    exact ⟨i,ix,iv,_,yx,(graphIn_iff tx fx ix yx).mpr (m.2 _ iv).2,b⟩
  intro h hy k high
  have map := (mapInRank_iff ty vy ay hy).mp k
  apply c h hy map
  intro z za
  obtain ⟨i,iy,iv,y,yy,p,b⟩ := high _ (ty _ ay _ za) za
  exact ⟨i,iv,by rw [map_at map ((graphIn_iff ty hy iy yy).mp p)];exact b⟩

theorem NoCofinalMap.quotient {f : M.obj} (c : NoCofinalMap M Y V α)
    (h : Local M Y) (vy : M.mem V Y) (dy : M.mem D Y) (ay : M.mem α Y)
    (fy : M.mem f Y) (m : M.Map f V D) (o : M.Onto f V D) : NoCofinalMap M Y D α := by
  intro g gy mg u
  obtain ⟨k,ky,p,q⟩ := h.compose vy dy ay fy gy m mg
  apply c k ky p
  intro z za
  obtain ⟨i,id',s⟩ := u _ za
  obtain ⟨j,jv,rfl⟩ := o _ id'
  exact ⟨j,jv,by rw [q _ jv];exact s⟩
end IU13B1.Neeman
