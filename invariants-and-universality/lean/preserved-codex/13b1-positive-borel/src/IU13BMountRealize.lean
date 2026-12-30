import IU13BMountTotal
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

theorem BoundedRead.internal (h : BoundedRead M V μ G J)
    (y : Local M Y) (b : Bounds M Y) (my : M.mem μ Y)
    (vy : M.mem V Y) (jy : M.mem J Y) :
    ∃ I B, M.mem I Y ∧ M.mem B Y ∧ M.Map I V B ∧ M.Onto I V B ∧ M.isTrans B ∧
      ∀ p, M.mem p V → M.app G p = M.app I p := by
  obtain ⟨I,iy,r⟩ := y.merge b my vy jy
  have whole p (pv : M.mem p V) := h.covers r y.toFiniteCore vy jy iy pv
  have m : M.Map I V J := by
    refine (r.map fun p pv => ?_).1
    have j := (h.total _ pv).2
    refine ⟨_,j,(r.2 p _ pv j).mp (whole p pv),?_⟩
    intro t tj g
    exact (h.recognized r ((r.2 p t pv tj).mpr g)).2.2.2.symm
  have eq p (pv : M.mem p V) := (map_at m (whole p pv)).symm
  have pred : Adm M (fun X s => ∃ p, M.mem p X ∧ graphIn M X (s 2) p (s 4)) :=
    (graphIn_adm M 2 0 4 (by decide) (by decide) (by decide)).some 0
  obtain ⟨B,by',k⟩ := y.sep jy iy (fun X Z t => ∃ p, M.mem p X ∧ graphIn M X Z p t) pred
  have read t : M.mem t B ↔ ∃ p, M.mem p V ∧ M.app I p = t := by
    rw [k]
    constructor
    · rintro ⟨tj,p,pY,g⟩
      have u := (graphIn_iff y.trans iy pY (y.trans _ jy _ tj)).mp g
      exact ⟨_,(pair_domain m u).1,map_at m u⟩
    rintro ⟨p,pv,rfl⟩
    have u := m.2 p pv
    exact ⟨u.1,p,y.trans _ vy _ pv,
      (graphIn_iff y.trans iy (y.trans _ vy _ pv) (y.trans _ jy _ u.1)).mpr u.2⟩
  refine ⟨I,B,iy,by',⟨m.1,fun _ pv => ⟨(read _).mpr ⟨_,pv,rfl⟩,(m.2 _ pv).2⟩⟩,
    fun _ a => (read _).mp a,?_,eq⟩
  intro t tb z zt
  obtain ⟨p,pv,rfl⟩ := (read _).mp tb
  rw [←eq _ pv] at zt
  obtain ⟨q,qp,qz⟩ := (h.law _ pv _).mp zt
  have qv := h.dom _ _ qp
  exact (read _).mpr ⟨q,qv,(eq _ qv).symm.trans qz⟩
end IU13B1.Neeman
