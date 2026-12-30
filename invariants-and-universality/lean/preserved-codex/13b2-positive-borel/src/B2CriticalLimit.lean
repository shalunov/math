import B2RivalSymbol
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

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

theorem rowCard.notSucc (ωa : V.sub V.omega a) :
    ¬ V.Card (V.succ a) := by
  intro c
  obtain ⟨f,h⟩ := V.relate (V.succ a) a (push a (push V.omega (V.env V.empty)))
    (fun s => (s 0 = s 2 ∧ s 1 = s 4) ∨ (V.mem (s 0) (s 3) ∧ s 1 = V.succ (s 0)) ∨
      (s 0 ≠ s 2 ∧ ¬ V.mem (s 0) (s 3) ∧ s 1 = s 0)) (by sets16410)
  change V.Rel (V.succ a) a f (fun x y =>
    (x = a ∧ y = V.empty) ∨ (V.mem x V.omega ∧ y = V.succ x) ∨
      (x ≠ a ∧ ¬ V.mem x V.omega ∧ y = x)) at h
  have na : ¬ V.mem a V.omega := fun w => not_self (ωa _ w)
  have z := V.laws.infinity.1.1
  have next := V.laws.infinity.1.2
  obtain ⟨fm,r⟩ := h.map (by
    intro x m
    by_cases e : x = a
    · subst x
      exact ⟨_,ωa _ z,.inl ⟨rfl,rfl⟩,by intro y _ t; simp [na] at t; exact t⟩
    by_cases v : V.mem x V.omega
    · exact ⟨_,ωa _ (next _ v),.inr (.inl ⟨v,rfl⟩),by intro y _ t; simp [e,v] at t; exact t⟩
    exact ⟨_,((V.mem_succ _ _).mp m).resolve_right e,.inr (.inr ⟨e,v,rfl⟩),
      by intro y _ t; simp [e,v] at t; exact t⟩)
  have inj : V.InjOn f (V.succ a) := by
    intro x y xm ym eq
    have g := r _ xm
    rw [eq] at g
    rcases g with ⟨rfl,u⟩|⟨w,u⟩|⟨_,w,u⟩ <;>
      rcases r _ ym with ⟨rfl,v⟩|⟨k,v⟩|⟨_,k,v⟩
    · rfl
    · exact (V.succ_ne _ (v.symm.trans u)).elim
    · exact (k (v ▸ (u.symm ▸ z : V.mem (V.app f y) V.omega))).elim
    · exact (V.succ_ne _ (u.symm.trans v)).elim
    · exact V.succ_inj w k (u.symm.trans v)
    · exact (k ((u.symm.trans v) ▸ next _ w)).elim
    · exact (w ((v.symm.trans u) ▸ z)).elim
    · exact (w ((v.symm.trans u) ▸ next _ k)).elim
    · exact u.symm.trans v
  have onto : V.Onto f (V.succ a) a := by
    intro y hy
    by_cases t : V.mem y V.omega
    · rcases omega_split t with rfl|⟨x,xw,rfl⟩
      · exact ⟨_,at_top _ _,map_at fm ((h.2 _ _ (at_top _ _) hy).mpr (.inl ⟨rfl,rfl⟩))⟩
      exact ⟨_,below_top (ωa _ xw),map_at fm ((h.2 _ _ (below_top (ωa _ xw)) hy).mpr
        (.inr (.inl ⟨xw,rfl⟩)))⟩
    exact ⟨y,below_top hy,map_at fm ((h.2 _ _ (below_top hy) hy).mpr
      (.inr (.inr ⟨by rintro rfl; exact not_self hy,t,rfl⟩)))⟩
  obtain ⟨g,t⟩ := V.relate a (V.succ a) (V.env f) (fun s => V.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change V.Rel a (V.succ a) g (fun x y => V.atPair f y x) at t
  obtain ⟨gm,q⟩ := t.map (by
    intro x m
    obtain ⟨y,w,rfl⟩ := onto _ m
    exact ⟨y,w,(fm.2 _ w).2,fun _ e p => inj _ _ e w (map_at fm p)⟩)
  refine c.2 _ (at_top _ _) ⟨g,gm,?_,?_⟩
  · intro x y u v e
    exact (map_at fm (q _ u)).symm.trans ((congrArg (V.app f) e).trans (map_at fm (q _ v)))
  exact fun x u => ⟨_,(fm.2 _ u).1,map_at gm ((t.2 _ _ (fm.2 _ u).1 u).mpr (fm.2 _ u).2)⟩


end IU13B2.Dyadic.InternalTree.Loom
