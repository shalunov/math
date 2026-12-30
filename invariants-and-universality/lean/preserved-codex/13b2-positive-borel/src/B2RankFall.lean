import B2RankedSection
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

theorem encodedDrop.reject (p : encodedDrop V F d X f) (w : words V F)
    (m : V.Map d F V.omega) (k : V.Map f V.omega κ) : ¬branch V V.omega d X := by
  rintro ⟨b,bm,e⟩
  obtain ⟨S,r⟩ := V.cut κ (push V.omega (push b (push d (push X (V.env f)))))
    (fun z => ∃ n s i, V.mem n (z 1) ∧ V.Map s n (z 1) ∧ V.sub s (z 2) ∧
      V.atPair (z 3) s i ∧ V.mem i (z 4) ∧ V.atPair (z 5) i (z 0)) (by sets16410)
  change ∀ u, V.mem u S ↔ V.mem u κ ∧ ∃ n s i, V.mem n V.omega ∧ V.Map s n V.omega ∧
    V.sub s b ∧ V.atPair d s i ∧ V.mem i X ∧ V.atPair f i u at r
  have appears (n s i) (a : V.mem n V.omega) (t : V.Map s n V.omega)
      (c : V.sub s b) (q : V.atPair d s i) (g : V.mem i X) : V.mem (V.app f i) S := by
    obtain ⟨u,v⟩ := k.2 _ (pair_domain m q).2
    exact (r _).mpr ⟨u,_,_,_,a,t,c,q,g,v⟩
  obtain ⟨_,_,s,c,q,g⟩ := e _ V.laws.infinity.1.1
  obtain ⟨u,x,h⟩ := V.laws.foundation S
    (nonempty_set (appears _ _ _ V.laws.infinity.1.1 s c q g))
  obtain ⟨_,n,y,i,a,l,z,t,v,u'⟩ := (r _).mp x
  have nw := V.laws.infinity.1.2 _ a
  obtain ⟨y',j,l',z',t',v'⟩ := e _ nw
  have sub : V.sub y y' := by
    intro r g
    obtain ⟨α,j,rfl⟩ := l.1 _ g
    have p := (l'.2 _ ((V.mem_succ _ _).mpr (.inl j))).2
    rw [←map_at bm (z _ g),map_at bm (z' _ p)]
    exact p
  apply h _ _ (appears _ _ _ nw l' z' t' v')
  rw [←map_at k u']
  exact p _ _ _ _ ((w _).mpr ⟨_,a,l⟩) ((w _).mpr ⟨_,nw,l'⟩) t t' v v'
    ⟨_,_,a,rfl,l,l',sub⟩

end IU13B2.Dyadic.InternalTree.Loom
