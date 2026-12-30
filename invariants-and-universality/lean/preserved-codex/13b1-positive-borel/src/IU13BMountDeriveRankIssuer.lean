import IU13BMountDeriveCritical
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

structure RankIssuer (M : ZFCModel.{0}) (α W Y j κ ρ E F H K l r : M.obj) : Prop where
  cut : Inaccessible M α
  hierarchy : levels M α W
  past : M.mem κ ρ
  below : M.mem ρ α
  strong : Inaccessible M κ
  regular : Inaccessible M ρ
  elem : Elementary M (M.app W α) Y j
  trans : M.isTrans Y
  inside : M.sub (M.app W α) Y
  fixed : ∀ i, M.mem i κ → M.app j i = i
  jump : M.mem ρ (M.app j κ)
  finite : Written M (M.app W α) Y j (M.app W α) κ ρ E F H K
  tables : SourceTables M (M.app W α) κ ρ E F H K l r

theorem lower_issuer (inc : Inaccessible M α) (lev : levels M α W)
    (kr : M.mem κ ρ) (ra : M.mem ρ α) (hr : Inaccessible M ρ)
    (el : Elementary M (M.power (M.app W α)) Y j) (ty : M.isTrans Y)
    (inside : M.sub (M.app W α) Y) (fixed : ∀ i, M.mem i κ → M.app j i = i)
    (jump : M.mem ρ (M.app j κ)) :
    ∃ f E F H K l r, RankIssuer M α W (M.app j (M.app W α)) f κ ρ E F H K l r ∧
      ∀ z, M.mem z (M.app W α) → M.app f z = M.app j z := by
  obtain ⟨f,m,t,s,b⟩ := lower_power el (lev.trans inc.1.1 (at_top _ _)) ty inside
    (fun _ => rank_power_mem inc lev)
  have ka := inc.1.1.1 _ ra _ kr
  have kx := lev.ordinals inc.1.1 (at_top _ _) _ ka
  have fk : ∀ i, M.mem i κ → M.app f i = i := fun i ik =>
    (b _ (lev.trans inc.1.1 (at_top _ _) _ kx _ ik)).trans (fixed _ ik)
  have fj : M.mem ρ (M.app f κ) := by rwa [b _ kx]
  have large := (m.map_ordinal t kx (ord_mem inc.1.1 ka)).1 _ fj
  have hk := inaccessible_critical inc lev ka m t (large _ kr) fk
  have lists := initial_lists inc.2.2.1 inc.2.1 lev (lev.ordinals inc.1.1 (at_top _ _) _ ra)
  have src := initial_stock inc.2.2.1 inc.2.1 lev
  obtain ⟨E,F,H,K,fin⟩ := write inc lev ka ra hk.2.1 m src.toFiniteCore t
    (fun _ h => h) large fk (fun _ h => s _ (lists _ h))
  obtain ⟨l,r,tbl⟩ := fin.tables inc lev ka hk hr
  exact ⟨f,E,F,H,K,l,r,⟨inc,lev,kr,ra,hk,hr,m,t,s,fk,fj,fin,tbl⟩,b⟩

end Derived
end IU13B1.Neeman
