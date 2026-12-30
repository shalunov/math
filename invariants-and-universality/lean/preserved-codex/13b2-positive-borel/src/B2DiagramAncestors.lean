import B2DiagramAttempts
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


theorem fixedFrame.singleton (d : fixedFrame V L I J U F) :
    ∃ n p, chartPath V V.omega V.empty I V.empty n p := by
  have m : V.Map V.empty V.empty V.omega := ⟨fun _ l => (V.laws.empty_spec _ l).elim,
    fun _ l => (V.laws.empty_spec _ l).elim⟩
  have z := V.laws.infinity.1.1
  obtain ⟨p,b,r⟩ := chartAppend m z
  have e := (r _ _).mpr (.inr ⟨rfl,rfl⟩)
  refine ⟨_,p,V.laws.infinity.1.2 _ z,(V.mem_succ _ _).mpr (.inr rfl),b,e,?_,?_⟩
  · intro i j x y ij _ b'
    have t := ((r _ _).mp b').resolve_left (V.laws.empty_spec _)
    exact (V.laws.empty_spec _ (t.1 ▸ ij)).elim
  intro i
  constructor
  · rintro (rfl|l)
    · exact ⟨_,e⟩
    exact (V.laws.empty_spec _ (d.forward _ _ l)).elim
  rintro ⟨k,l⟩
  exact .inl (((r _ _).mp l).resolve_left (V.laws.empty_spec _)).2

theorem fixedFrame.append (d : fixedFrame V L I J U F)
    (z : V.mem n V.omega) (v : chartPred V I k n)
    (a : chartPath V V.omega V.empty I k m p) :
    ∃ l q, chartPath V V.omega V.empty I (V.succ n) l q := by
  obtain ⟨mw,zero,h,r,step,last⟩ := a
  obtain ⟨q,b,e⟩ := chartAppend h (V.laws.infinity.1.2 _ z)
  have hit x (u : TreeStep V I x k) : V.atPair I x (V.succ n) := by
    rcases u with rfl|l
    · exact v.1
    exact d.trans _ _ _ l v.1
  refine ⟨_,q,V.laws.infinity.1.2 _ mw,(V.mem_succ _ _).mpr (.inl zero),b,
    (e _ _).mpr (.inl r),?_,?_⟩
  · intro i j x y l a₁ a₂
    rcases (e _ _).mp a₂ with c|⟨rfl,rfl⟩
    · have jm := (pair_domain h c).1
      rcases (e _ _).mp a₁ with t|⟨rfl,_⟩
      · exact step i j x y l t c
      exact (IU16410.not_self V _ ((ord_mem V.omega_ord mw).1 _ jm _ l)).elim
    rcases (e _ _).mp a₁ with t|⟨rfl,_⟩
    · exact hit _ ((last _).mpr ⟨_,t⟩)
    exact (IU16410.not_self V _ l).elim
  intro i
  constructor
  · rintro (rfl|a)
    · exact ⟨_,(e _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
    obtain ⟨j,t⟩ := (last _).mp (v.2 _ a)
    exact ⟨_,(e _ _).mpr (.inl t)⟩
  rintro ⟨j,t⟩
  rcases (e _ _).mp t with c|w
  · exact .inr (hit _ ((last _).mpr ⟨_,c⟩))
  exact .inl w.2

theorem fixedFrame.ancestors (d : fixedFrame V L I J U F) (i : V.obj)
    (iw : V.mem i V.omega) : ∃ n p, chartPath V V.omega V.empty I i n p := by
  have u : ∀ m, V.mem m V.omega → ∀ k, (V.mem k m ∨ k = m) →
      ∃ n p, chartPath V V.omega V.empty I k n p := by
    refine V.induct (push V.omega (push V.empty (V.env I)))
      (fun s => ∀ k, (V.mem k (s 0) ∨ k = s 0) →
        ∃ n p, chartPath V (s 1) (s 2) (s 3) k n p)
      (by unfold chartPath TreeStep; sets16410) ?_ ?_
    · intro k r
      change V.mem k V.empty ∨ k = V.empty at r
      rw [r.resolve_left (V.laws.empty_spec _)]
      exact d.singleton
    intro n nw ih k l
    change V.mem k (V.succ n) ∨ k = V.succ n at l
    rcases l with a|rfl
    · exact ih k ((V.mem_succ _ _).mp a)
    obtain ⟨j,p⟩ := d.pred n nw
    obtain ⟨m,q,t⟩ := ih j (p.early d.forward nw).2
    exact d.append nw p t
  exact u _ iw _ (.inr rfl)

end IU13B2.Dyadic.InternalTree.Loom
