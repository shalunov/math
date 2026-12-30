import B2RankDecode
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
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

theorem laterWindow (i : V.mem j V.omega) (a : V.mem k V.omega) :
    ∃ n, V.mem n V.omega ∧ V.mem j n ∧ V.mem k n := by
  obtain ⟨n,r,l,s⟩ := raw_bound (V.laws.infinity.1.2 _ i) (V.laws.infinity.1.2 _ a)
  exact ⟨n,r,l _ ((V.mem_succ _ _).mpr (.inr rfl)),s _ ((V.mem_succ _ _).mpr (.inr rfl))⟩

theorem allWindows.row (d : Grid V π) (h : real V x) (z : V.mem i V.omega)
    (w : ∀ n, V.mem n V.omega → matchWindow V π i n x a) : rawRow V π a i x := by
  intro j
  constructor
  · intro s
    have r := (V.laws.power_spec _ _).mp h _ s
    obtain ⟨k,kω,e⟩ := d.total z r
    obtain ⟨n,nω,v,u⟩ := laterWindow r kω
    exact ⟨k,(w _ nω _ _ v u e).mp s,e⟩
  rintro ⟨k,b,e⟩
  obtain ⟨_,r,t⟩ := address_fields d e
  obtain ⟨n,nω,v,u⟩ := laterWindow r t
  exact (w _ nω _ _ v u e).mpr b

theorem allWindows.rank (o : observes V K a X) (m : V.Map f V.omega κ)
    (w : ∀ n, V.mem n V.omega → rankWindow V J K n a f) : fallsOn V J X f := by
  intro i j s t e
  obtain ⟨iw,p,u,pw,d,l⟩ := (o _).mp s
  obtain ⟨jw,q,v,qw,r,h⟩ := (o _).mp t
  obtain ⟨b,bw,ib,jb⟩ := laterWindow iw jw
  obtain ⟨c,cw,pc,qc⟩ := laterWindow pw qw
  obtain ⟨n,nw,bn,cn⟩ := raw_bound bw cw
  exact w n nw _ _ _ _ (bn _ ib) (bn _ jb) ⟨p,u,cn _ pc,d,l⟩ ⟨q,v,cn _ qc,r,h⟩ e
    (m.2 _ iw).2 (m.2 _ jw).2

theorem rankTree.projection (r : rankTree V π γ κ K J A D T)
    (d : Grid V π) (b : letterBank V γ κ A D) (h : real V x) (k : real V y) :
    ordinalProjection V γ T x y ↔ rankReads V π K J κ x y := by
  refine ⟨fun l => ?_,fun w => w.path d b r⟩
  obtain ⟨a,f,ar,fm,o⟩ := l.decode b r
  obtain ⟨X,t⟩ := observe_set V K a
  exact ⟨a,X,f,ar,⟨allWindows.row d h V.laws.infinity.1.1 (fun _ e => (o _ e).1),
    allWindows.row d k (V.laws.infinity.1.2 _ V.laws.infinity.1.1) (fun _ e => (o _ e).2.1)⟩,
    t,fm,allWindows.rank t fm (fun _ e => (o _ e).2.2)⟩

end IU13B2.Dyadic.InternalTree.Loom
