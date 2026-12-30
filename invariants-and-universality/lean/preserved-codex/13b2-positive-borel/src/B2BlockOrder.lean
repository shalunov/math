import B2OriginalWinners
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}

theorem ordinal_suborder (o : V.Ordinal κ) (u : V.sub J κ) :
    ∃ T c, V.Ordinal T ∧ V.Map c J T ∧ V.Onto c J T ∧ V.InjOn c J ∧
      ∀ x y, V.mem x J → V.mem y J → (V.mem (V.app c x) (V.app c y) ↔ V.mem x y) := by
  have sep : ∀ x y, V.mem x J → V.mem y J → x ≠ y → ∃ z, V.mem z J ∧ Separates V z x y := by
    intro x y v w h
    rcases o.2.2 _ _ (u _ v) (u _ w) with e|e|e
    · exact (h e).elim
    · exact ⟨x,v,.inr ⟨e,fun b => not_self b⟩⟩
    exact ⟨y,w,.inl ⟨e,fun b => not_self b⟩⟩
  obtain ⟨T,c,m,t,i,b,s⟩ := collapse_extensional_factor_image sep
  refine ⟨T,c,⟨b,?_,?_⟩,m,t,i,s⟩
  · intro x a y j z k
    obtain ⟨p,l,rfl⟩ := t _ a
    obtain ⟨q,r,rfl⟩ := t _ (b _ a _ j)
    obtain ⟨d,v,rfl⟩ := t _ (b _ (b _ a _ j) _ k)
    exact (s _ _ v l).mpr (o.2.1 _ (u _ l) _ ((s _ _ r l).mp j) _ ((s _ _ v r).mp k))
  intro x y a d
  obtain ⟨p,l,rfl⟩ := t _ a
  obtain ⟨q,r,rfl⟩ := t _ d
  rcases o.2.2 _ _ (u _ l) (u _ r) with z|z|z
  · exact .inl (congrArg (V.app c) z)
  · exact .inr (.inl ((s _ _ l r).mpr z))
  exact .inr (.inr ((s _ _ r l).mpr z))

theorem increasing_initial_part (o : V.Card κ) (u : V.sub J κ)
    (size : V.AtMost κ J) (s : V.sub ν₀ κ) :
    ∃ f, V.Map f ν₀ J ∧
      ∀ i j, V.mem i ν₀ → V.mem j ν₀ → V.mem i j → V.mem (V.app f i) (V.app f j) := by
  obtain ⟨T,c,t,m,v,h,l⟩ := ordinal_suborder o.1 u
  have st : V.sub κ T := (V.ord_compare t o.1).resolve_right (fun a =>
    smaller o a (IU16410.ZFCModel.trans size ⟨c,m,h⟩))
  obtain ⟨R,r⟩ := V.relate ν₀ J (V.env c) (fun a => V.atPair (a 2) (a 1) (a 0)) (by sets16410)
  change V.Rel ν₀ J R (fun i x => V.atPair c x i) at r
  obtain ⟨f,g,a⟩ := select r (by
    intro i k
    obtain ⟨x,b,rfl⟩ := v _ (st _ (s _ k))
    exact ⟨x,b,(m.2 _ b).2⟩)
  refine ⟨f,g,?_⟩
  intro i j p q e
  apply (l _ _ (g.2 _ p).1 (g.2 _ q).1).mp
  rwa [map_at m (a i p),map_at m (a j q)]


end IU13B2.Dyadic.InternalTree.Loom
