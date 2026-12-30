import B2RankTree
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

theorem rawRow.window (h : rawRow V π a i x) (d : Grid V π)
    (u : takeBits V x n b) (v : takeBits V a n c) : matchWindow V π i n b c :=
  fun _ _ j k e => (u.within j).trans ((h.read d e).trans (v.within k).symm)

theorem visibleAt.seen (h : visibleAt V K n b i) (t : takeBits V a n b)
    (o : observes V K a X) (w : V.mem n V.omega) (r : V.mem i n) : V.mem i X := by
  obtain ⟨m,u,v,s,e⟩ := h
  have mn := (ord_mem V.omega_ord w).1 _ v
  exact (o _).mpr ⟨V.omega_ord.1 _ w _ r,m,u,V.omega_ord.1 _ w _ v,(t.lower mn).mp s,e⟩

theorem rankReads.path (h : rankReads V π K J κ x y) (d : Grid V π)
    (b : letterBank V γ κ A D) (r : rankTree V π γ κ K J A D T) :
    ordinalProjection V γ T x y := by
  obtain ⟨a,X,f,_,⟨r₀,r₁⟩,o,fm,fall⟩ := h
  obtain ⟨H,hm,w⟩ := b.encode fm a
  refine ⟨H,hm,fun n hn => ?_⟩
  have sub := V.omega_ord.1 _ hn
  obtain ⟨W,wm,wh⟩ := restrict_map hm sub
  obtain ⟨F,gm,gf⟩ := restrict_map fm sub
  obtain ⟨c,cx⟩ := observe_prefix V x n
  obtain ⟨l,ly⟩ := observe_prefix V y n
  obtain ⟨z,za⟩ := observe_prefix V a n
  refine ⟨W,wm,wh,c,l,_,_,_,cx,ly,rfl,rfl,rfl,r.entry.mpr
    ⟨hn,cx.asSub,ly.asSub,wm,z,F,za.asSub,gm,?_,r₀.window d cx za,r₁.window d ly za,?_⟩⟩
  · intro i k u p q
    obtain ⟨e,t⟩ := w i k u (wh _ p) (gf _ q)
    exact ⟨(za.within (pair_domain gm q).1).trans e,t⟩
  intro i j u v a₁ a₂ h₁ h₂ e p q
  rw [← map_at fm (show V.atPair f i u from gf _ p),
    ← map_at fm (show V.atPair f j v from gf _ q)]
  exact fall _ _ (h₁.seen za o hn a₁) (h₂.seen za o hn a₂) e

end IU13B2.Dyadic.InternalTree.Loom
