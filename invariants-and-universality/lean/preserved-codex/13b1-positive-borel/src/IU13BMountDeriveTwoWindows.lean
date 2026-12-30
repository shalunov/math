import IU13BMountDeriveExtendPlane
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c : M.obj}
open RankSets IU16410.ZFCModel.Bank13B2
namespace Derived
variable (kit : Kit M X Y j κ ρ I J D A E F H)
variable (m : Plane M X κ ρ E F H T R P G)
variable {T' R' P' G' f' : M.obj}
variable (m₀ : Plane M X κ ρ E F H T R P G) (m₁ : Plane M Z κ ρ E F H T' R' P' G')
  (el₀ : Elementary M X P f) (el₁ : Elementary M Z P' f')
  (co₀ : Constants M X κ G a P f) (co₁ : Constants M Z κ G' a P' f')
include m₀ m₁ el₀ el₁ co₀ co₁

theorem two_windows (ar : M.mem a ρ) (lx : M.mem L X) (lz : M.mem L Z)
    (tr : M.isTrans L) (low : LowTerms M X κ L ρ E V) (high : LowTerms M Z κ L ρ E V) :
    M.app f L = M.app f' L ∧ ∀ p, M.mem p V → M.app G p = M.app G' p := by
  have u := m₀.window lx ar (co₀.values _ lx)
  have v := m₁.window lz ar (co₁.values _ lz)
  have sub := low_sub m₀.terms low (m₀.loc.trans _ lx)
  have sub' := low_sub m₁.terms high (m₁.loc.trans _ lz)
  obtain ⟨A,rel⟩ := M.relate (M.app f L) (M.app f' L) (push V (push G (M.env G')))
    (fun s => ∃ p, M.mem p (s 2) ∧ M.atPair (s 3) p (s 0) ∧ M.atPair (s 4) p (s 1))
    (by sets16410)
  change M.Rel (M.app f L) (M.app f' L) A
    (fun x y => ∃ p, M.mem p V ∧ M.atPair G p x ∧ M.atPair G' p y) at rel
  have side p (pv : M.mem p V) := (u _).mpr ⟨p,(low _).mp pv,rfl⟩
  have side' p (pv : M.mem p V) := (v _).mpr ⟨p,(high _).mp pv,rfl⟩
  obtain ⟨eq,agree⟩ := actual_selected_rigid (el₀.map_trans m₀.trans lx tr)
    (el₁.map_trans m₁.trans lz tr) rel (by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := (u _).mp hx
      have pv := (low _).mpr hp
      exact ⟨_,side' _ pv,p,pv,(m₀.map.2 _ (sub _ pv)).2,(m₁.map.2 _ (sub' _ pv)).2⟩)
    (by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := (v _).mp hy
      have pv := (high _).mpr hp
      exact ⟨_,side _ pv,p,pv,(m₀.map.2 _ (sub _ pv)).2,(m₁.map.2 _ (sub' _ pv)).2⟩)
    (by
      rintro x y z t _ _ _ _ ⟨p,pv,px,py⟩ ⟨q,qv,qz,qt⟩
      rw [←map_at m₀.map px,←map_at m₀.map qz,←map_at m₁.map py,←map_at m₁.map qt]
      exact (m₀.edge p q (sub _ pv) (sub _ qv)).trans (m₁.edge p q (sub' _ pv) (sub' _ qv)).symm)
  exact ⟨eq,fun p pv => agree _ _ (side _ pv) (side' _ pv)
    ⟨p,pv,(m₀.map.2 _ (sub _ pv)).2,(m₁.map.2 _ (sub' _ pv)).2⟩⟩

end Derived
end IU13B1.Neeman
