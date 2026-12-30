import B2TallActual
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

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {op : V.obj → V.obj → Prop} {l : V.obj}

def goodIndex (V : ZFCModel.{0}) (F i : V.obj) :=
  ∀ z, V.atPair F i z → V.Ordinal z ∧ ∀ k y, V.mem k i → V.atPair F k y → V.mem y z

theorem relativeHistory.increases (hist : relativeHistory V op l F)
    (o : V.Ordinal l) (up : ∀ i z, V.Ordinal i → op i z → V.Ordinal z ∧ V.mem i z) :
    ∀ i, V.mem i (V.succ l) → goodIndex V F i := by
  obtain ⟨_,_,rfl,m,h⟩ := hist
  obtain ⟨D,d⟩ := V.cut (V.succ l) (V.env F) (fun s => ¬goodIndex V (s 1) (s 0))
    (by unfold goodIndex IU16410.Sets.Ordinal IU16410.Sets.isTrans; sets16410)
  change ∀ i, V.mem i D ↔ V.mem i (V.succ l) ∧ ¬goodIndex V F i at d
  intro i a
  by_contra fail
  obtain ⟨j,b,p⟩ := V.laws.foundation _ (nonempty_set ((d _).mpr ⟨a,fail⟩))
  obtain ⟨q,n⟩ := (d _).mp b
  have s := ordinal_succ_native o
  have t := ord_mem s q
  have prev k (e : V.mem k j) : goodIndex V F k :=
    Classical.byContradiction (fun r => p _ e ((d _).mpr ⟨s.1 _ q _ e,r⟩))
  apply n
  intro z v
  by_cases l₀ : ∃ k, V.mem k j ∧ j = V.succ k
  · obtain ⟨k,e,u⟩ := l₀
    have a₁ := (m.2 _ (s.1 _ q _ e)).2
    have c := prev _ e _ a₁
    obtain ⟨r,h₀⟩ := up _ _ c.1 ((h _ _ v).1 _ _ e u a₁)
    refine ⟨r,?_⟩
    intro k' y w g
    rw [u] at w
    rcases (V.mem_succ _ _).mp w with l₁|rfl
    · exact r.1 _ h₀ _ (c.2 _ _ l₁ g)
    rwa [← map_at m g]
  have eq := (h _ _ v).2 l₀
  have inside x (e : V.mem x z) : V.Ordinal x := by
    obtain ⟨k,y,u,r,f₀⟩ := (eq _).mp e
    exact ord_mem (prev _ u _ r).1 f₀
  refine ⟨⟨?_,fun _ w => (inside _ w).1,fun _ _ w y => ord_trichotomy_native (inside _ w) (inside _ y)⟩,?_⟩
  · intro x w y a₁
    obtain ⟨k,r,u,g,q₁⟩ := (eq _).mp w
    exact (eq _).mpr ⟨_,_,u,g,(prev _ u _ g).1.1 _ q₁ _ a₁⟩
  intro k y w g
  have u : V.mem (V.succ k) j := by
    rcases V.ord_compare (ordinal_succ_native (ord_mem t w)) t with l₁|l₁
    · refine (l₀ ⟨k,w,V.laws.ext _ _ (fun x => ⟨l₁ _,?_⟩)⟩).elim
      intro m₁
      rcases (V.mem_succ _ _).mp m₁ with m₂|rfl
      · exact t.1 _ w _ m₂
      exact w
    exact l₁
  have c := (m.2 _ (s.1 _ q _ u)).2
  exact (eq _).mpr ⟨_,_,u,c,(prev _ u _ c).2 _ _ (at_top _ _) g⟩

end IU13B2.Dyadic.InternalTree.Loom
