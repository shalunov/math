import B2StampLower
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

theorem recordedStems.valid_new (ι : Inclusion V N₀) (c : recordedStems V F d Y Q K)
    (w : words V F) (m : V.Map d F V.omega) (l : V.InjOn d F)
    {a X : N₀.obj} (o : observes N₀ (ι.j K) a X) :
    valid N₀ (ι.j F) (ι.j d) X := by
  intro s t i j hs ht sub p q h
  obtain ⟨s₀,sf,rfl⟩ := (ι.members _ _).mp hs
  obtain ⟨t₀,tf,rfl⟩ := (ι.members _ _).mp ht
  obtain ⟨_,ri,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι m) p).2
  obtain ⟨_,_,rfl⟩ := (ι.members _ _).mp (pair_domain (lift_map ι m) q).2
  obtain ⟨_,n,u,nω,k,r⟩ := (o _).mp h
  rw [← ι.natural] at nω
  obtain ⟨_,nw,rfl⟩ := (ι.members _ _).mp nω
  obtain ⟨_,_,rfl⟩ := old_word ι nw k.asSub
  obtain ⟨b,v,bw,bn,e,z⟩ := c.down w m l sf tf ((rank_subset ι).mp sub)
    ((ι.graph _ _ _).mp p) ((ι.graph _ _ _).mp q) ((rank_stamp ι).mp r)
  exact (o _).mpr ⟨(rank_nat ι).mpr ri,_,_,(rank_nat ι).mpr bw,
    (k.lower ((rank_subset ι).mpr bn)).mp ((checked_slice ι).mpr e),(rank_stamp ι).mpr z⟩

def sectionSearch (V : ZFCModel.{0}) (π K d x y : V.obj) :=
  ∃ a X, real V a ∧ rawInputs V π x y a ∧ observes V K a X ∧ ¬branch V V.omega d X

theorem treeFrom.new_pairs (ι : Inclusion V N₀) {p : V.obj → V.obj → Prop}
    (h : treeFrom V π F d J γ κ A D K T p) (g : Grid V π)
    (w : words V F) (m : V.Map d F V.omega) (l : V.InjOn d F)
    (e : sectionArrows V F d J) (b : letterBank V γ κ A D)
    (s : N₀.sub N₀.omegaOne (ι.j κ))
    {x y : N₀.obj} (rx : real N₀ x) (ry : real N₀ y) :
    ordinalProjection N₀ (ι.j γ) (ι.j T) x y ↔
      sectionSearch N₀ (ι.j π) (ι.j K) (ι.j d) x y := by
  obtain ⟨r,_,_,_,c⟩ := h
  rw [r.receiving ι g b rx ry]
  have dm := lift_map ι m
  rw [ι.natural] at dm
  have ww := rank_words ι w
  have ee := e.image ι
  constructor
  · rintro ⟨a,X,f,ar,i,o,fm,q⟩
    exact ⟨a,X,ar,i,o,((ee.ranks o.real).mp q).reject ww dm fm⟩
  rintro ⟨a,X,ar,i,o,q⟩
  obtain ⟨f,fm,v⟩ := encode_section_rank ww dm (lift_inj ι m l)
    (c.valid_new ι w m l o) o.real q s
  exact ⟨a,X,f,ar,i,o,fm,(ee.ranks o.real).mpr v⟩

end IU13B2.Dyadic.InternalTree.Loom
