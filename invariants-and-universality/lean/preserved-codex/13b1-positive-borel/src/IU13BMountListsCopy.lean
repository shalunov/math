import IU13BMountPoint
import IU13BMountOrdinals
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T R P G d a : M.obj}

theorem Plane.lists (p : Plane M Q κ Λ E F H T R P G) (q : HasLists M Q Q)
    (u : Fragment M P) (bp : Bounds M P) (labels : HasLists M P Λ)
    (al : M.mem a Λ) (dq : M.mem d Q) (id' : M.Map d κ κ)
    (same : ∀ i, M.mem i κ → M.app d i = i) (seed : ∀ i, M.mem i Λ → ev M G d i = i) :
    HasLists M P P := by
  intro S ms
  obtain ⟨W,w⟩ := M.relate M.omega T (push S (M.env G))
    (fun s => ∃ y, M.atPair (s 2) (s 0) y ∧ M.atPair (s 3) (s 1) y) (by sets16410)
  change M.Rel M.omega T W (fun i t => ∃ y, M.atPair S i y ∧ M.atPair G t y) at w
  obtain ⟨Y,m,r⟩ := select w (by
    intro i iw
    obtain ⟨t,tt,e⟩ := p.onto _ (ms.2 _ iw).1
    exact ⟨t,tt,_,(ms.2 _ iw).2,e ▸ (p.map.2 _ tt).2⟩)
  obtain ⟨f,l,mf,ml,read⟩ := split_terms p.terms m
  have fq := q _ mf
  obtain ⟨J,jp,v⟩ := p.constant_image fq al
  have pair i (iw : M.mem i M.omega) :
      ∃ y, FixedImage M Q κ G a (M.app f i) y ∧ M.atPair J i y ∧
        M.atPair y (M.app l i) (M.app S i) := by
    obtain ⟨x,_,hx⟩ := p.constant_image (p.loc.trans _ p.loc.nat _ iw) al
    obtain ⟨y,_,hy⟩ := p.constant_image (mf.2 _ iw).1 al
    have ij := p.image_pair al v hx hy (mf.2 _ iw).2
    rw [p.fixed_omega al _ iw _ hx] at ij
    obtain ⟨z,h,k⟩ := r _ iw
    have value := (map_at p.map k).trans (map_at ms h).symm
    have e := (read _ iw).1
    rw [e] at value
    have ent : Entry M Q κ Λ E (M.app f i) (M.app l i) := by
      obtain ⟨_,_,D,A,lq,b,pf,ea,ba,e'⟩ := (p.terms _).mp (m.2 _ iw).1
      obtain ⟨u',v'⟩ := ordered_inj (M := M) (e.symm.trans e')
      rw [u',v']
      exact ⟨lq,b,D,A,pf,ea,ba⟩
    have gy := p.seed_pair al hy ent dq id' same (seed _ (ml.2 _ iw).1)
    change ev M G (M.app f i) (M.app l i) = M.app S i at value
    rw [value] at gy
    exact ⟨_,hy,ij,gy⟩
  refine row_from_values u bp jp (labels _ ml) ms ?_ ?_
  · intro i iw
    obtain ⟨y,_,e,k⟩ := pair _ iw
    exact ⟨_,_,e,(ml.2 _ iw).2,k⟩
  intro i iw t b z jit lib tz
  obtain ⟨y,hy,e,k⟩ := pair _ iw
  have yy := p.functional fq v mf jit e
  rw [yy,←map_at ml lib] at tz
  obtain ⟨D,g⟩ := (read _ iw).2
  exact p.functional (mf.2 _ iw).1 hy g.2.map k tz
end IU13B1.Neeman
