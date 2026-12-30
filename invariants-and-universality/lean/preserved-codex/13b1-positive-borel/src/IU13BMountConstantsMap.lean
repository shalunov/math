import IU13BMountConstImage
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
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

structure Constants (M : ZFCModel.{0}) (Q κ G a P i : M.obj) : Prop where
  map : M.Map i Q P
  values : ∀ x, M.mem x Q → FixedImage M Q κ G a x (M.app i x)

theorem Plane.constants (p : Plane M Q κ Λ E F H T R P G) (al : M.mem a Λ) :
    ∃ i, Constants M Q κ G a P i := by
  obtain ⟨W,w⟩ := M.relate Q P (push Q (push κ (push G (M.env a))))
    (fun s => FixedImage M (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold FixedImage; sets16410)
  change M.Rel Q P W (FixedImage M Q κ G a) at w
  obtain ⟨i,m,r⟩ := select w (fun _ h => p.constant_image h al)
  exact ⟨i,m,r⟩

theorem Transfer.constant_square
    (d : Transfer M Y X Z Q π σ κ ρ E F θ J L)
    (m : Lifted M Q σ κ ρ E F H l r T R P G) (q : Stocked M Q)
    (u : OnTerms M Z N P ρ π σ G₀ G j)
    (ar : M.mem a ρ) (co : Constants M Z κ G₀ a N i)
    (cp : Constants M Q (M.app σ κ) G (M.app σ a) P s) :
    ∀ x, M.mem x Z → M.app j (M.app i x) = M.app s (M.app π x) := by
  have kq : M.mem (M.app σ κ) Q := d.fix _ d.kl ▸ (d.pred.1.2 _ (d.common _ d.kl)).1
  have p := m.plane q kq
  have al := (d.issuer.mem_iff (d.fromIssuer.trans _ d.r _ ar) d.r).mpr ar
  intro x xz
  obtain ⟨f,fz,fm,eq,_,rfl,h⟩ := co.values _ xz
  obtain ⟨g,c⟩ := d.fixed xz fz fm eq
  exact p.constant_unique al al ⟨_,(d.pred.1.2 _ fz).1,g,c,_,rfl,u.read _ _ _ fz ar h⟩
    (cp.values _ (d.pred.1.2 _ xz).1)
end IU13B1.Neeman
