import IU13BMountBankTranslate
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


namespace Bank
open Calculus
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}
variable {m : Nat} {p₁ p₂ q₁ q₂ : Pred M}
variable {b₀ : Book M X Y m U V K}

theorem carry (p : Local M X) (q : Local M Y) (e : Elementary M X Y j) (m : Nat)
    (hi : 8 ≤ m) (hw : ∀ {U V K : M.obj} (b : Book M X Y m U V K), Wrote b p₁ p₂)
    (ax : M.mem a X) (bx : M.mem b X) (cx : M.mem c X) :
    p₁ X (push a (push b (M.env c))) ↔
      p₂ Y (push (M.app j a) (push (M.app j b) (M.env (M.app j c)))) := by
  obtain ⟨U,u⟩ := M.map_space (num M m) X
  obtain ⟨V,v⟩ := M.map_space (num M m) Y
  obtain ⟨K,k,r⟩ := actual_least_closed_family u v
  obtain ⟨D,E,d,h,g⟩ := hw ⟨hi,u,v,k,p,q⟩
  obtain ⟨s,ms,fs,ls⟩ := Emb.triple (num M m) ax bx cx
  obtain ⟨t,mt,ft,lt⟩ := Emb.triple (num M m) (e.1.2 _ ax).1 (e.1.2 _ bx).1 (e.1.2 _ cx).1
  have su := (u s).mpr ms
  have tv := (v t).mpr mt
  rw [←d.2 _ su _ fs,←h.2 _ tv _ ft]
  apply e.2.2 _ (num_mem M m) U V u v D E ((r _ _).mp g) s t su tv
  intro i hi'
  by_cases h0 : i = num M 0
  · subst i
    rw [ft _ hi',fs _ hi']
    rfl
  by_cases h1 : i = num M 1
  · subst i
    rw [ft _ hi',fs _ hi']
    rfl
  rw [lt _ hi' h0 h1,ls _ hi' h0 h1]

theorem fix_nat (p : Local M X) (q : Local M Y) (e : Elementary M X Y j)
    (nw : M.mem n M.omega) : M.app j n = n := by
  have nx := p.trans _ p.nat _ nw
  exact (carry (p₁ := Digit M n) (p₂ := Digit M n) p q e 8 (by decide)
    (fun b => b.digit _ nw) nx nx nx).mp rfl

end Bank
end IU13B1.Neeman
