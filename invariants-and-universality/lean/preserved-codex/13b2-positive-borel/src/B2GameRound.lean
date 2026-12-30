import B2GameMarkers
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


def runAt (V : ZFCModel.{0}) (P T E f x y n : V.obj) :=
  ∃ u, V.Map u (V.succ n) P ∧ V.atPair u V.empty x ∧ V.atPair u n y ∧
    ∀ i, V.mem i n → ∀ z t, V.atPair u i z → V.atPair u (V.succ i) t →
      followsPlan V P T E f z t

theorem runAt.start (g : V.mem x P) (T E f : V.obj) :
    runAt V P T E f x x V.empty := by
  obtain ⟨_,r⟩ := V.relate (V.succ V.empty) P (V.env x) (fun q => q 1 = q 2) (by sets16410)
  obtain ⟨u,m,v⟩ := select r (fun _ _ => ⟨x,g,rfl⟩)
  have h : V.app u V.empty = x := v _ (at_top _ _)
  have t : V.atPair u V.empty x := h ▸ (m.2 _ (at_top _ _)).2
  exact ⟨u,m,t,t,fun _ l => (V.laws.empty_spec _ l).elim⟩

theorem runAt.add (r : runAt V P T E f x y n) (h : V.mem n V.omega)
    (b : followsPlan V P T E f y z) : runAt V P T E f x z (V.succ n) := by
  obtain ⟨u,m,a,l,t⟩ := r
  obtain ⟨_,p⟩ := V.relate (V.succ (V.succ n)) P (push u (push (V.succ n) (V.env z)))
    (fun q => (V.mem (q 0) (q 3) ∧ V.atPair (q 2) (q 0) (q 1)) ∨
      (q 0 = q 3 ∧ q 1 = q 4)) (by sets16410)
  obtain ⟨v,j,q⟩ := select p (by
    intro i w
    rcases (V.mem_succ _ _).mp w with s|rfl
    · exact ⟨_,(m.2 _ s).1,.inl ⟨s,(m.2 _ s).2⟩⟩
    exact ⟨z,b.1,.inr ⟨rfl,rfl⟩⟩)
  have atOld i (w : V.mem i (V.succ n)) : V.atPair u i (V.app v i) := by
    rcases q _ (below_top w) with a|⟨e,_⟩
    · exact a.2
    change i = V.succ n at e
    exact (IU16410.not_self V i (e.symm ▸ w)).elim
  have top : V.app v (V.succ n) = z := by
    rcases q _ (at_top _ _) with a|a
    · exact (IU16410.not_self V _ a.1).elim
    exact a.2
  obtain ⟨i,s,k⟩ := m.1 _ a
  have w : V.mem V.empty (V.succ n) := (ordered_inj (M:=V) k).1.symm ▸ s
  refine ⟨v,j,?_,?_,?_⟩
  · rw [← map_at m a,map_at m (atOld _ w)]
    exact (j.2 _ (below_top w)).2
  · rw [← top]
    exact (j.2 _ (at_top _ _)).2
  intro i iw u₀ v₀ c d
  rw [← map_at j c,← map_at j d]
  rcases (V.mem_succ _ _).mp iw with p|rfl
  · have o := ord_mem V.omega_ord h
    have b' : V.mem (V.succ i) (V.succ n) := by
      apply (ord_compare (ordinal_succ_native (ord_mem o p)) (ordinal_succ_native o)).resolve_left
      intro h'
      rcases (V.mem_succ _ _).mp (h' _ (at_top _ _)) with m'|rfl
      · exact IU16410.not_self V n (o.1 _ p _ m')
      exact IU16410.not_self V _ p
    exact t _ p _ _ (atOld _ iw) (atOld _ b')
  rw [← map_at m (atOld _ iw),map_at m l,top]
  exact b

end IU13B2.Dyadic.InternalTree.Loom
