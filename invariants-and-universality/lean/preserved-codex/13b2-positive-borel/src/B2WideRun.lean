import B2WideStep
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


open Fragment
variable {S₁ C g₀ : V.obj}
def wideRegion (V : ZFCModel.{0}) (H S₁ k : V.obj) :=
  ∀ A, V.mem A S₁ ↔ V.sub A H ∧ V.AtMost A k

theorem wideRegionExists (V : ZFCModel.{0}) (H k : V.obj) : ∃ S₁, wideRegion V H S₁ k := by
  obtain ⟨S₁,h⟩ := V.cut (V.power H) (V.env k)
    (fun t => V.AtMost (t 0) (t 1)) (by sets16410)
  exact ⟨S₁,fun _ => (h _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)⟩

theorem wideExpand (q : V.InfiniteCard k) (r : wideRegion V H S₁ k) (h : Rule V H f) :
    ∃ g₀, V.Map g₀ S₁ S₁ ∧ ∀ X, V.mem X S₁ → Fragment.Step V H f X (V.app g₀ X) := by
  obtain ⟨b,d⟩ := V.relate S₁ S₁ (push H (V.env f))
    (fun e => Fragment.Step V (e 2) (e 3) (e 0) (e 1)) (by
      unfold Fragment.Step
      have aux (a i j k : Nat) : V.D (fun e => V.atPair (e a) (V.ordered (e i) (e j)) (e k)) := by
        have t : V.D (fun e => ∃ z, z = V.ordered (e i) (e j) ∧ V.atPair (e a) z (e k)) := by
          int16410
        exact t.congr (fun e => ⟨fun ⟨_,rfl,l⟩ => l,fun l => ⟨_,rfl,l⟩⟩)
      repeat first | apply aux | apply D.sub | apply D.atom | apply D.imp | apply D.every |
        apply D.both)
  change V.Rel S₁ S₁ b (Fragment.Step V H f) at d
  apply select d
  intro A hA
  obtain ⟨sub,c⟩ := (r _).mp hA
  obtain ⟨B,t,m,p⟩ := wideStep h sub q c
  exact ⟨_,(r _).mpr ⟨t,m⟩,p⟩

structure wideRows (V : ZFCModel.{0}) (H f A u k : V.obj) : Prop where
  start : V.app u V.empty = A
  rows : ∃ S₁, V.Map u V.omega S₁
  inside : ∀ n, V.mem n V.omega → V.sub (V.app u n) H
  small : ∀ n, V.mem n V.omega → V.AtMost (V.app u n) k
  next : ∀ n, V.mem n V.omega → Fragment.Step V H f (V.app u n) (V.app u (V.succ n))

theorem wideSequence (q : V.InfiniteCard k) (h : Rule V H f) (sub : V.sub A H) (c : V.AtMost A k) :
    ∃ u, wideRows V H f A u k := by
  obtain ⟨S₁,r⟩ := wideRegionExists V H k
  obtain ⟨g₀,m,l⟩ := wideExpand q r h
  obtain ⟨u,v,t⟩ := V.iterate m ((r _).mpr ⟨sub,c⟩)
  refine ⟨u,map_at v t.1,⟨_,v⟩,fun _ n => ((r _).mp (v.2 _ n).1).1,
    fun _ n => ((r _).mp (v.2 _ n).1).2,?_⟩
  intro n hn
  rw [V.run_eval m v t _ hn]
  exact l _ (v.2 _ hn).1

theorem wideRows.increasing (w : wideRows V H f A g₀ k)
    (hi : V.mem i V.omega) (hj : V.mem j V.omega) (h : V.mem i j) :
    V.sub (V.app g₀ i) (V.app g₀ j) := by
  obtain ⟨_,m⟩ := w.rows
  have aux : ∀ n, V.mem n V.omega → ∀ a b, V.atPair g₀ i a → V.atPair g₀ n b →
      V.mem i n → V.sub a b := by
    refine V.induct (push g₀ (V.env i))
      (fun e => ∀ a b, V.atPair (e 1) (e 2) a → V.atPair (e 1) (e 0) b →
        V.mem (e 2) (e 0) → V.sub a b) (by int16410) ?_ ?_
    · exact fun _ _ _ _ l => (V.laws.empty_spec _ l).elim
    intro n hn prev a b u v t
    have eq : V.app g₀ (V.succ n) = b := map_at m v
    subst b
    apply fun x hx => (w.next n hn).1 x ?_
    rcases (V.mem_succ _ _).mp t with k|k
    · exact prev a _ u (m.2 _ hn).2 k x hx
    have e : V.app g₀ i = a := map_at m u
    subst a
    exact (show i = n from k) ▸ hx
  exact aux j hj _ _ (m.2 _ hi).2 (m.2 _ hj).2 h



end IU13B2.Dyadic.InternalTree.Loom
