import IU13BMountDeriveSquareBound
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

namespace Derived
variable {I' J' D' C' B' d m a' b' n' δ γ : M.obj}

/-- The maximum is itself one of the two coordinates. This extra constraint
makes every internal ordinal square an initial segment. -/
theorem sort_square (o : M.Ordinal κ) (sq : M.Product κ κ I) :
    ∃ R, M.WellOrder I R ∧ ∀ m, M.mem m κ → ∀ a b, M.mem a m → M.mem b m →
      ∀ z, M.mem z I → M.atPair R z (M.ordered a b) →
        ∃ x y, M.mem x m ∧ M.mem y m ∧ z = M.ordered x y := by
  obtain ⟨P,hP⟩ := M.relate I κ (M.env κ) (fun s => ∃ y, s 0 = M.ordered (s 1) y) (by sets16410)
  obtain ⟨Q,hQ⟩ := M.relate I κ (M.env κ) (fun s => ∃ x, s 0 = M.ordered x (s 1)) (by sets16410)
  obtain ⟨f,hf,pf⟩ := select hP fun z hz => by
    obtain ⟨x,y,hx,_,e⟩ := (sq _).mp hz
    exact ⟨x,hx,y,e⟩
  obtain ⟨g,hg,pg⟩ := select hQ fun z hz => by
    obtain ⟨x,y,_,hy,e⟩ := (sq _).mp hz
    exact ⟨y,hy,x,e⟩
  have pair (z) (hz : M.mem z I) : z = M.ordered (M.app f z) (M.app g z) := by
    obtain ⟨y,e⟩ := pf _ hz
    obtain ⟨x,q⟩ := pg _ hz
    exact e.trans (congrArg (M.ordered _) (ordered_inj (M := M) (e.symm.trans q)).2)
  obtain ⟨D,d⟩ := M.relate I κ (M.env κ)
    (fun s => ∃ x y, s 0 = M.ordered x y ∧
      (x = s 1 ∨ y = s 1) ∧ (x = s 1 ∨ M.mem x (s 1)) ∧
      (y = s 1 ∨ M.mem y (s 1))) (by sets16410)
  obtain ⟨u,hu,bound⟩ := select d fun z hz => by
    obtain ⟨x,y,hx,hy,e⟩ := (sq _).mp hz
    rcases o.2.2 _ _ hx hy with v|v|v
    · exact ⟨_,hy,x,y,e,.inr rfl,.inl v,.inl rfl⟩
    · exact ⟨_,hy,x,y,e,.inr rfl,.inr v,.inl rfl⟩
    · exact ⟨_,hx,x,y,e,.inl rfl,.inl rfl,.inr v⟩
  obtain ⟨R,w,le⟩ := lex_order o hu hf hg fun x y hx hy ex ey =>
    (pair x hx).trans (by rw [ex,ey]; exact (pair _ hy).symm)
  refine ⟨R,w,?_⟩
  intro m mk a b am bm z zi lt
  have ab := (sq _).mpr ⟨_,_,o.1 _ mk _ am,o.1 _ mk _ bm,rfl⟩
  obtain ⟨x,y,eq,sel,_,_⟩ := bound _ ab
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  have um : M.mem (M.app u (M.ordered a b)) m := sel.elim (fun t => (congrArg (fun z => M.mem z m) t).mp am) (fun t => (congrArg (fun z => M.mem z m) t).mp bm)
  have tm := o.2.1 _ mk
  have zm : M.mem (M.app u z) m := (le _ _ zi ab lt).elim
    (fun e => e.symm ▸ um) (fun v => tm _ um _ v)
  obtain ⟨x,y,eq,_,p,q⟩ := bound _ zi
  exact ⟨x,y,p.elim (fun e => e.symm ▸ zm) (fun t => tm _ zm _ t),
    q.elim (fun e => e.symm ▸ zm) (fun t => tm _ zm _ t),eq⟩

end Derived
end IU13B1.Neeman
