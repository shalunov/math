import RelayExtenderSupportFamilyNative
import IU13BEmbOrdinals

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

def supportCutoff {V : ZFCModel.{0}} (ell : V.obj) := V.succ (V.succ (V.succ ell))

private theorem pair_rank_step {V : ZFCModel.{0}} {θ R α x y : V.obj}
    (h : levels V θ R) (next : V.mem (V.succ α) (V.succ θ))
    (hx : V.mem x (V.app R α)) (hy : V.mem y (V.app R α)) :
    V.mem (V.pair x y) (V.app R (V.succ α)) :=
  (h.2 _ next _).mpr ⟨α,at_top _ _,fun z hz =>
    ((V.laws.pair_spec x y z).mp hz).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)⟩

/-- Any actual internal n-tuple of ordinals below ell is in V_(ell+3).
No external induction is used, so the statement covers the model's own
possibly nonstandard finite tuples. -/
theorem tuple_in_support_cutoff {V : ZFCModel.{0}} {θ R ell n z : V.obj}
    (h : levels V θ R) (o : V.Ordinal θ) (cθ : V.mem (supportCutoff ell) (V.succ θ))
    (nell : V.sub n ell) (z₀ : V.Map z n ell) :
    V.mem z (V.app R (supportCutoff ell)) := by
  let ell₁ := V.succ ell
  let ell₂ := V.succ ell₁
  have h₂ : V.mem ell₂ (V.succ θ) := below_top (below_le o cθ (at_top _ _))
  have h₁ : V.mem ell₁ (V.succ θ) := below_top (below_le o h₂ (at_top _ _))
  have hl : V.mem ell (V.succ θ) := below_top (below_le o h₁ (at_top _ _))
  have v := h.ordinals o hl
  refine (h.2 _ cθ _).mpr ⟨ell₂,at_top _ _,?_⟩
  intro t hz
  obtain ⟨i,in',rfl⟩ := z₀.1 _ hz
  have x := v _ (nell _ in')
  have y := v _ (z₀.2 _ in').1
  exact pair_rank_step h h₂ (pair_rank_step h h₁ x x) (pair_rank_step h h₁ x y)

/-- Cut the same genuine strength embedding to the explicit rank
needed by every support tuple of ordinals below ell, and actually derive
the whole internally coded family of its finite-arity seed sections. -/
theorem strength_all_finite_seeds_at_cutoff
    {V : ZFCModel.{0}} {δ H κ ell W : V.obj}
    (i : Inaccessible V δ) (v : levels V δ W)
    (kδ : V.mem κ δ) (ωκ : V.mem V.omega κ)
    (kell : V.mem κ ell) (ellδ : V.mem ell δ)
    (sc : StrongBelow V δ H κ) :
    ∀ θ, V.Ordinal θ → V.mem δ θ →
      ∃ R N j G C I F,
        levels V θ R ∧ V.isTrans N ∧ Elementary V (V.app R θ) N j ∧
        V.Map G V.omega (V.app W δ) ∧
        (∀ n, V.mem n V.omega → SupportStock V n κ (V.app G n)) ∧
        (∀ D, V.mem D C ↔ ∃ n, V.mem n V.omega ∧ D = V.app G n) ∧
        (∀ D, V.mem D C → V.mem (V.power D) (V.app W δ)) ∧
        V.mem κ (V.app R θ) ∧ (∀ b, V.mem b κ → V.app j b = b) ∧
        SeedTable V (V.app R θ) N j C I F ∧
        (∀ x, V.mem x (V.app R (supportCutoff ell)) →
          (V.mem x H ↔ V.mem x (V.app j H))) ∧
        ∀ n z, V.mem n V.omega → V.Map z n ell →
          V.mem z N ∧ V.mem z (V.app j (V.app G n)) ∧
          SeedSection V j (V.app G n) z (V.app F (V.ordered (V.app G n) z)) := by
  intro θ θo δθ
  have l₁ := inaccessible_no_last_rank i _ ellδ
  have l₂ := inaccessible_no_last_rank i _ l₁
  have l₃ : V.mem (supportCutoff ell) δ := inaccessible_no_last_rank i _ l₂
  have elll : V.mem ell (supportCutoff ell) :=
    (V.mem_succ _ _).mpr (.inl ((V.mem_succ _ _).mpr (.inl (at_top _ _))))
  have kl : V.mem κ (supportCutoff ell) :=
    (ord_mem i.1.1 l₃).1 _ elll _ kell
  obtain ⟨G,C,g,stk,range,pows⟩ := all_finite_support_stocks i v kδ
  obtain ⟨R,N,j,I,F,r,nt,e,_,kx,fix,jump,sub,read,table⟩ :=
    strength_with_seed_sections v (sc _ kl l₃) pows θ θo δθ
  have mid := r.agree v θo (below_top δθ) (at_top _ _)
  have into : V.sub (V.app W δ) (V.app R θ) := by
    rw [← mid]
    exact r.mono θo (at_top _ _) δθ
  have kno := ord_mem i.1.1 kδ
  have knImg := e.map_ordinal nt kx kno
  have lImg : V.mem ell (V.app j κ) := knImg.1 _ jump _ elll
  have domell : V.sub ell (V.app j κ) := fun x xl => knImg.1 _ lImg _ xl
  refine ⟨R,N,j,G,C,I,F,r,nt,e,g,stk,range,pows,kx,fix,table,read,?_⟩
  intro n z nn zn
  have nk := kno.1 _ ωκ _ nn
  have nd := i.1.1.1 _ kδ _ nk
  have nell : V.sub n ell := fun x hx =>
    (ord_mem i.1.1 ellδ).1 _ kell _ (kno.1 _ nk _ hx)
  have zY := sub _ (tuple_in_support_cutoff r θo
    (below_top (θo.1 _ δθ _ l₃)) nell zn)
  have nx := into _ (v.ordinals i.1.1 (at_top _ _) _ nd)
  have D_X := into _ (g.2 _ nn).1
  have Dstock : ∀ f, V.mem f (V.app G n) ↔ V.Map f n κ :=
    fun f => (stk _ nn f).trans supportMap_iff
  have iz : V.Map z (V.app j n) (V.app j κ) := by
    rw [fix _ nk]
    refine ⟨zn.1,fun x hx => ⟨domell _ (zn.2 _ hx).1,(zn.2 _ hx).2⟩⟩
  have zm := (elementary_full_function_space e (r.trans θo (at_top _ _)) nt
    nx kx D_X Dstock _ zY).mpr iz
  exact ⟨zY,zm,table.2.2 _ _ ((range _).mpr ⟨n,nn,rfl⟩) zY zm⟩

end IU13B2.Dyadic.InternalTree.Loom
