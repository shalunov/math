import B2ColumnBox
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

structure jointMark (V : ZFCModel.{0}) (δ W H ρ Z : V.obj) : Prop where
  small : V.sub Z (V.app W δ)
  left : ∀ x, V.atPair Z V.empty x ↔ V.mem x H
  right : ∀ x, V.atPair Z (V.succ V.empty) x ↔ V.mem x ρ

theorem jointMark.make (a : Inaccessible V δ) (v : levels V δ W)
    (b : V.sub H (V.app W δ)) (m : V.Map ρ δ (V.app W δ)) :
    ∃ Z, jointMark V δ W H ρ Z := by
  obtain ⟨Z,r⟩ := V.cut (V.app W δ)
    (push H (push ρ (push V.empty (V.env (V.succ V.empty)))))
    (fun s => (∃ x, V.mem x (s 1) ∧ s 0 = V.ordered (s 3) x) ∨
      ∃ x, V.mem x (s 2) ∧ s 0 = V.ordered (s 4) x) (by sets16410)
  have ord := v.ordinals a.1.1 (at_top _ _)
  have z := a.1.1.1 _ a.2.1 _ V.laws.infinity.1.1
  have p {x y} := @rank_limit_closed_ordered V δ W x y v a.1.1 (inaccessible_no_last_rank a)
  have n : V.empty ≠ V.succ V.empty := by
    intro e
    have h : V.mem V.empty (V.succ V.empty) := at_top _ _
    rw [← e] at h
    exact V.laws.empty_spec _ h
  refine ⟨Z,fun _ q => ((r _).mp q).1,?_,?_⟩
  · intro x
    constructor
    · intro h
      rcases ((r _).mp h).2 with ⟨y,q,e⟩|⟨y,_,e⟩
      · exact (ordered_inj (M := V) e).2.symm ▸ q
      exact (n (ordered_inj (M := V) e).1).elim
    intro h
    exact (r _).mpr ⟨p (ord _ z) (b _ h),.inl ⟨_,h,rfl⟩⟩
  intro x
  constructor
  · intro h
    rcases ((r _).mp h).2 with ⟨y,_,e⟩|⟨y,q,e⟩
    · exact (n (ordered_inj (M := V) e).1.symm).elim
    exact (ordered_inj (M := V) e).2.symm ▸ q
  intro h
  obtain ⟨y,q,rfl⟩ := m.1 _ h
  exact (r _).mpr ⟨p (ord _ (inaccessible_no_last_rank a _ z)) (p (ord _ q) (m.2 _ q).1),
    .inr ⟨_,h,rfl⟩⟩

theorem enum_subset (a : Inaccessible V δ) (v : levels V δ W) (m : V.Map ρ δ (V.app W δ)) :
    V.sub ρ (V.app W δ) := by
  intro x h
  obtain ⟨i,q,rfl⟩ := m.1 _ h
  exact rank_limit_closed_ordered v a.1.1 (inaccessible_no_last_rank a)
    (v.ordinals a.1.1 (at_top _ _) _ q) (m.2 _ q).1

end IU13B2.Dyadic.InternalTree.Loom
