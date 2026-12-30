import B2SpanBoundGame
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


variable {ω₁ J₁ U₁ E₁ y₁ b₁ o₁ : V.obj}
variable {C₁ O₁ R₁ F₁ E₂ A₁ M₁ V₁ Y₂ : V.obj}
variable {L₀ L₁ D₀ D₁ E₀ W₀ R₀ J₂ L₂ D₂ : V.obj}

structure internalRounds (V : ZFCModel.{0}) (Δ Z J L₀ L₁ D₀ E₀ E₁ W₀ W₁ U U₁ Ω : V.obj) : Prop where
  left : V.Map L₀ V.omega U
  right : V.Map L₁ V.omega U
  parents : V.Map D₀ V.omega V.omega
  enter : V.Map E₀ V.omega U₁
  back : V.Map E₁ V.omega U₁
  lower : V.Map W₀ V.omega Ω
  upper : V.Map W₁ V.omega Ω
  skip : ∀ i, V.mem i V.omega → ¬V.mem i Δ →
    V.app L₀ i = V.app L₁ i ∧ V.app D₀ i = V.app Z i ∧
    V.app E₀ i = V.app E₁ i ∧ V.app W₀ i = V.app W₁ i
  rise : ∀ i, V.mem i V.omega → V.mem (V.app W₁ i) (V.app W₀ (V.succ i))
  outward : ∀ i, V.mem i V.omega → V.mem i Δ →
    V.mem (V.app W₀ i) (V.app W₁ i) ∧ ∃ j, issuedFrom V J D₀ i j ∧
      relativeStep V (V.app L₁ j) (V.app L₀ i) (V.app L₁ i) (V.app E₀ i) (V.app W₀ i)
        (fun η => V.mem η (V.app W₁ j))
  inward : ∀ i, V.mem i V.omega →
    relativeStep V (V.app L₀ i) (V.app L₁ i) (V.app L₀ (V.succ i)) (V.app E₁ i) (V.app W₁ i)
      (fun η => V.mem i Δ → V.mem η (V.app W₀ i))

theorem internalRounds.stage (s : internalRounds V Δ Z J L₀ L₁ D₀ E₀ E₁ W₀ W₁ U U₁ Ω)
    (p : roundClock V Δ Z J) :
    ∃ L D E W, internalLinks V L D E W U U₁ ∧ spliced V Z J L L₀ L₁ ∧
      spliced V Z J D D₀ Z ∧ spliced V Z J E E₀ E₁ ∧ spliced V Z J W W₀ W₁ := by
  obtain ⟨L,l,b⟩ := p.zip s.left s.right (fun _ w t => (s.skip _ w t).1)
  obtain ⟨D,d,a⟩ := p.zip s.parents p.base (fun _ w t => (s.skip _ w t).2.1)
  obtain ⟨E,e,c⟩ := p.zip s.enter s.back (fun _ w t => (s.skip _ w t).2.2.1)
  obtain ⟨W,u,f⟩ := p.zip s.lower s.upper (fun _ w t => (s.skip _ w t).2.2.2)
  have rise : ∀ k, V.mem k V.omega → V.mem (V.app W k) (V.app W (V.succ k)) := by
    intro k h
    obtain ⟨i,w,⟨rfl,t⟩|rfl⟩ := p.split h
    · rw [(f _ w).1,← p.issue _ w t,(f _ w).2]
      exact (s.outward _ w t).1
    rw [(f _ w).2,f.next p w]
    exact s.rise _ w
  have earlier : ∀ k, V.mem k V.omega → V.mem (V.app D k) (V.succ k) := by
    intro k h
    obtain ⟨i,w,⟨rfl,t⟩|rfl⟩ := p.split h
    · obtain ⟨j,⟨y,v⟩,_⟩ := (s.outward _ w t).2
      rw [(a _ w).1,v]
      exact below_top (p.before _ w _ y)
    rw [(a _ w).2,V.mem_succ]
    exact (p.after w).symm
  suffices step : ∀ k, V.mem k V.omega →
      relativeStep V (V.app L (V.app D k)) (V.app L k) (V.app L (V.succ k))
        (V.app E k) (V.app W k) (fun η => V.mem (V.app D k) k → V.mem η (V.app W (V.app D k))) by
    refine ⟨L,D,E,W,⟨⟨l,d,e,?_,earlier,?_⟩,⟨_,u⟩,rise,step⟩,b,a,c,f⟩
    · intro i w
      rcases omega_split w with rfl|⟨n,t,rfl⟩
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,y,_⟩ := step _ w
        have z := y.trans
        rcases (V.mem_succ _ _).mp (earlier _ w) with h|h
        · exact (V.laws.empty_spec _ h).elim
        rwa [h] at z
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,y,_⟩ := step _ t
      exact y.target
    intro i w
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,y,_⟩ := step _ w
    exact y.arrow
  intro k h
  obtain ⟨i,w,⟨rfl,t⟩|rfl⟩ := p.split h
  · obtain ⟨j,⟨y,v⟩,g⟩ := (s.outward _ w t).2
    have jw := V.omega_ord.1 _ w _ y
    rw [(a _ w).1,v,(b _ jw).2,(b _ w).1,← p.issue _ w t,(b _ w).2,(c _ w).1,
      (f _ w).1,(f _ jw).2]
    exact g.mapGuard (fun _ h _ => h)
  rw [(a _ w).2,(b _ w).1,(b _ w).2,b.next p w,(c _ w).2,(f _ w).2,(f _ w).1]
  apply (s.inward _ w).mapGuard
  intro x r t
  apply r
  by_contra no
  rw [p.pad _ w no] at t
  exact IU16410.not_self V _ t

end IU13B2.Dyadic.InternalTree.Loom
