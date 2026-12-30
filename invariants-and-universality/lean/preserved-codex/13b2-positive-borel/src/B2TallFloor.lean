import B2TallBounds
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


structure cardinalFloor (V : ZFCModel.{0}) (κ H ν : V.obj) : Prop where
  high : uncountableHeight V κ
  levelsOk : levels V κ H
  low : Inaccessible V ν
  below : V.mem ν κ
  least : ∀ u, V.mem u ν → ¬ Inaccessible V u

theorem cardinalFloor.inside (r : cardinalFloor V κ H ν)
    (t : V.isTrans X) (s' : V.sub (V.app H ν) X)
    (o : V.Ordinal η) (w : widthGuard V X V.omega η) (l : stageLevel V X η A) :
    V.sub (V.app H ν) A := by
  have z := r.high.1.1
  have b := r.below
  have v := r.levelsOk
  have h := r.low
  by_cases p : V.mem ν η
  · exact l.includeRank o p s' v z b
  by_cases m : ν = η
  · subst η
    rw [l.agrees t s' v z b]
    exact fun _ y => y
  have q : V.mem η ν := by
    rcases V.ord_compare o h.1.1 with x|x
    · have e := (V.ord_compare h.1.1 o).resolve_right p
      exact (m (V.laws.ext _ _ (fun _ => ⟨x _,e _⟩))).elim
    exact x
  obtain ⟨W,v₀⟩ := v.restrict z b
  rw [v.agree v₀ z (below_top b) (at_top _ _)] at s'
  have g : widthGuard V (V.app W ν) V.omega η := ⟨w.1,fun _ a =>
    ⟨fun _ u => (w.2 _ a).1 _ (s' _ u),
      fun _ y p _ u => (w.2 _ a).2 _ (s' _ y) p _ (s' _ u)⟩⟩
  exact (r.least _ q (widthGuard.up h v₀ o
    (v₀.ordinals h.1.1 (at_top _ _) _ q) g)).elim

section
variable {C J' : V.obj}
variable (sp : localSpan V X Y D Z c e j C B N μ ℓ J' K η b A' T' p i' F')
include sp in
theorem localSpan.fixesSmallAtCard (r : cardinalFloor V κ H ν)
    (z : V.sub (V.app H ν) C) (td : V.isTrans Q) (d : Count V Q) :
    ∀ x, V.mem x Q → V.app i' x = x := by
  obtain ⟨W,h⟩ := r.levelsOk.restrict r.high.1.1 r.below
  rw [r.levelsOk.agree h r.high.1.1 (below_top r.below) (at_top _ _)] at z
  have l := r.low
  have c₀ := chartSmall.regular l.2.1 l.2.2.1 h
  have s := c₀.contains td d
  have v := sp.record
  obtain ⟨g,e₀,q⟩ := sp.span.strict.restrict sp.span.forward v.cut
  rw [sp.image] at e₀
  intro x m
  obtain ⟨p,w,a⟩ := V.onto_of_small d ⟨_,m⟩
  have ω₀ := rank_omega_mem l h
  have u₀ := c₀.map (V.refl_bound _) (h.trans l.1.1 (at_top _ _) _ ω₀) w s.1
  rw [← q _ (z _ (s.1 _ m))]
  exact (chartCountableFixed e₀ v.core.source v.core.target (z _ ω₀) (z _ s.2)
    (z _ u₀) w a td).2 _ m
end

theorem widthGuard.leastAtCard (h : uncountableHeight V κ) (v : levels V κ H)
    (b : Inaccessible V β) (m : V.mem β κ) :
    ∃ ν, V.mem ν κ ∧ V.sub ν β ∧ Inaccessible V ν ∧ ∀ τ', V.mem τ' ν → ¬ Inaccessible V τ' := by
  obtain ⟨P,p⟩ := V.cut (V.succ β) (push (V.app H κ) (V.env V.omega))
    (fun s => widthGuard V (s 1) (s 2) (s 0)) (by apply widthGuard.definable)
  change ∀ z, V.mem z P ↔ V.mem z (V.succ β) ∧ widthGuard V (V.app H κ) V.omega z at p
  obtain ⟨ν,t,r⟩ := V.laws.foundation _ (nonempty_set ((p _).mpr ⟨at_top _ _,widthGuard.down b _⟩))
  obtain ⟨q,a⟩ := (p _).mp t
  have s : V.sub ν β ∧ V.mem ν κ := by
    rcases (V.mem_succ _ _).mp q with z|rfl
    · exact ⟨b.1.1.1 _ z,h.1.1.1 _ m _ z⟩
    exact ⟨fun _ n => n,m⟩
  have u := v.ordinals h.1.1 (at_top _ _) _ s.2
  exact ⟨_,s.2,s.1,widthGuard.upAtCard h v (ord_mem h.1.1 s.2) u a,fun _ z k =>
    r _ z ((p _).mpr ⟨below_top (s.1 _ z),widthGuard.down k _⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom
