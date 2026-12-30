import IU13BMountBankDown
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

theorem no_cofinal_image (t : M.isTrans X) (u : M.isTrans Y)
    (e : Elementary M X Y j) (kx : M.mem κ X) (ax : M.mem α X)
    (h : NoCofinalMap M X κ α) : NoCofinalMap M Y (M.app j κ) (M.app j α) := by
  let test : Pred M := fun Z v =>
    ∃ f, M.mem f Z ∧ MapInRank M Z (v 0) (v 1) f ∧
      ∀ x, M.mem x Z → M.mem x (v 1) → ∃ i, M.mem i Z ∧ M.mem i (v 0) ∧
        ∃ y, M.mem y Z ∧ graphIn M Z f i y ∧ (x = y ∨ M.mem x y)
  have adm : Adm M test := by
    have g := graphIn_adm M 3 5 6 (by decide) (by decide) (by decide)
    have s := (g.and ((equal M 4 6).or (member M 4 6))).some 6
    have a := ((member M 4 1).imp (((member M 5 0).and s).some 5)).all 4
    exact ((mapInRank_adm M).and a).some 3
  intro f fy m co
  have ky := (e.1.2 _ kx).1
  have ay := (e.1.2 _ ax).1
  have no : ¬ test X (push κ (push α (M.env α))) := by
    rintro ⟨g,gx,w,r⟩
    have a := (mapInRank_iff t kx ax gx).mp w
    apply h _ gx a
    intro x xa
    obtain ⟨i,ix,ik,y,yx,p,d⟩ := r _ (t _ ax _ xa) xa
    exact ⟨_,ik,by rw [map_at a ((graphIn_iff t gx ix yx).mp p)]; exact d⟩
  apply no
  apply (e.transfer3 adm kx ax ax).mpr
  refine ⟨_,fy,(mapInRank_iff u ky ay fy).mpr m,fun x _ xa => ?_⟩
  obtain ⟨i,ik,q⟩ := co _ xa
  have iy := u _ ky _ ik
  have zy := u _ ay _ (m.2 _ ik).1
  exact ⟨_,iy,ik,_,zy,(graphIn_iff u fy iy zy).mpr (m.2 _ ik).2,q⟩

theorem next_selects (r₀ : RegularCut M N α U A) (w : M.mem M.omega α)
    (sn : M.mem (M.succ α) N) (el : Elementary M N P j) (p : Local M P)
    (nt : Next M (M.app j A) B β F H X f A s e D ρ σ)
    (ka : M.mem κ A) (fixed : M.app F κ = M.app j κ)
    (small : NoCofinalMap M N κ α) :
    Los.Selects M X (M.app s κ) := by
  obtain ⟨r,w'⟩ := regular_image r₀ w el p.trans sn
  have kn := r₀.hist.trans _ r₀.inner _ ka
  have bound := no_cofinal_image r₀.hist.trans p.trans el kn r₀.hist.height small
  apply select_down nt.stock.toLocal (r.relative_local p w') nt.elem (nt.arrow.1.2 _ ka).1
  rw [nt.commutes _ ka,fixed]
  exact Los.selects_at_cut r p w' ((el.mem_iff kn r₀.inner).mpr ka) bound

end Bank
end IU13B1.Neeman
