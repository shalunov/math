import IU13BMountDeriveEvaluation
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

structure Factor (M : ZFCModel.{0}) (X Y j κ ρ E G P c : M.obj) : Prop where
  map : M.Map c P Y
  read : ∀ f a, Entry M X κ ρ E f a → M.app c (ev M G f a) = M.app (M.app j f) a
  inj : M.InjOn c P
  member : ∀ u v, M.mem u P → M.mem v P → (M.mem (M.app c u) (M.app c v) ↔ M.mem u v)

include kit m in
theorem Kit.factor : ∃ c, Factor M X Y j κ ρ E G P c := by
  obtain ⟨c,rel⟩ := M.relate P Y (push G (push T (M.env j)))
    (fun s => ∃ p f a h, M.mem p (s 3) ∧ M.atPair (s 2) p (s 0) ∧
      p = M.ordered f a ∧ M.atPair (s 4) f h ∧ M.atPair h a (s 1)) (by sets16410)
  change M.Rel P Y c (fun x y => ∃ p f a h, M.mem p T ∧ M.atPair G p x ∧
    p = M.ordered f a ∧ M.atPair j f h ∧ M.atPair h a y) at rel
  obtain ⟨c',cm,r⟩ := select rel (by
    intro u up
    obtain ⟨p,pt,rfl⟩ := m.onto _ up
    obtain ⟨f,a,rfl,uf⟩ := entry m.terms pt
    obtain ⟨yh,atp,_⟩ := kit.evaluate m uf
    exact ⟨_,yh,_,_,_,_,pt,(m.map.2 _ pt).2,rfl,(kit.elem.1.2 _ uf.1).2,atp⟩)
  have read f a (u : Entry M X κ ρ E f a) :
      M.app c' (ev M G f a) = M.app (M.app j f) a := by
    obtain ⟨p,g,b,h,pt,ap,rfl,jg,atp⟩ := r _ (m.map.2 _ (u.stock m.terms)).1
    obtain ⟨g',b',eq,v⟩ := entry m.terms pt
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    rw [←map_at kit.elem.1 jg] at atp
    exact ((kit.evaluate m v).2.2 _ atp).symm.trans ((kit.comparison m v u true).mp (map_at m.map ap))
  refine ⟨c',cm,read,?_,?_⟩
  · intro u v up vp h
    obtain ⟨p,pt,rfl⟩ := m.onto _ up
    obtain ⟨p',pt',rfl⟩ := m.onto _ vp
    obtain ⟨f,a,rfl,uf⟩ := entry m.terms pt
    obtain ⟨g,b,rfl,vg⟩ := entry m.terms pt'
    exact (kit.comparison m uf vg true).mpr (((read _ _ uf).symm.trans h).trans (read _ _ vg))
  intro u v up vp
  obtain ⟨p,pt,rfl⟩ := m.onto _ up
  obtain ⟨p',pt',rfl⟩ := m.onto _ vp
  obtain ⟨f,a,rfl,uf⟩ := entry m.terms pt
  obtain ⟨g,b,rfl,vg⟩ := entry m.terms pt'
  change M.mem (M.app c' (ev M G f a)) (M.app c' (ev M G g b)) ↔ _
  rw [read _ _ uf,read _ _ vg]
  exact (kit.comparison m uf vg false).symm

end Derived
end IU13B1.Neeman
