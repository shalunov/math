import CohenInternal.Project
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

theorem detectD (p : Op M) (i : N M) (X : Real M) (a : Num C I) :
    D C (fun t => Detect p i (I t) X) :=
  (detect_test p (kon i) ident).definition a (RV.const X)

theorem detect_later (h : Detect p i w (graph B)) (v : InCyl R w) (l : lo w ≤ n) :
    Detect p i (Cyl R n) (graph B) := by
  obtain ⟨t,u,a⟩ := (detect_iff _ _ _ _).mp h
  apply (detect_iff _ _ _ _).mpr
  refine ⟨t,u,fun j b => ?_⟩
  obtain ⟨d,e⟩ := a j b
  have k : lo (look (p.need (cp i t)) j) < lo (Cyl R n) := by
    rw [Cyl,lo_tab]
    exact tll d l
  exact ⟨k,(join_agree B (own R n) _ k).symm.trans ((join_agree B v _ d).trans e)⟩

/-- The compactness argument happens in the book's Cantor space in M. -/
theorem detect_bound (d : Region M P₁) (l : Local m P₁)
    (h : ∀ r, P₁ r → Hits p (graph (join B r)) i) :
    ∃ n, ∀ r, P₁ r → ∀ k, n ≤ k → Detect p i (Cyl r k) (graph B) := by
  let w := (Num.norm (V.root M)).hi
  obtain ⟨U,u⟩ := mark_set (fun _ v => lo v = m ∧ P₁ (sample v))
    ((w.lo.eq (Num.const _)).and (d (sampleD w)))
  obtain ⟨W,o⟩ := mark_set (fun _ v => Detect p i v (graph B)) (detectD _ _ _ w)
  have e (r) : stage U 0 m r ↔ P₁ r := by
    constructor
    · rintro ⟨v,_,a,g⟩
      obtain ⟨q,s⟩ := (u _ _).mp a
      apply l _ _ _ s
      rw [← q]
      exact (sample_mem v).same g
    intro s
    have t : lo (Cyl r m) = m := by rw [Cyl,lo_tab]
    exact ⟨_,.inl t,(u _ _).mpr ⟨t,l _ _ (agreeCyl (sample_mem _)) s⟩,own r m⟩
  have v (r) (a : stage U 0 m r) : OpenAt W 0 r := by
    obtain ⟨t,y,z,b⟩ := (cert_spec _ _ _ _).mp (h r ((e _).mp a))
    exact ⟨y,(o _ _).mpr ((detect_iff _ _ _ _).mpr ⟨t,z⟩),b⟩
  obtain ⟨n,a⟩ := finite_cover v
  refine ⟨n,fun r s k t => ?_⟩
  obtain ⟨j,c,y,q⟩ := a _ ((e _).mpr s)
  exact detect_later ((o _ _).mp y) q (ll c t)

def Layer (p : Op M) (i u d : N M) (B r : Real M) :=
  InCyl r u ∧ Detect p i (Cyl r d) (graph B)

theorem layerR (p : Op M) (i u d : N M) (B : Real M) : Region M (Layer p i u d B) :=
  fun r => (inCylD r (Num.const _)).and (detectD _ _ _ (cylD r (Num.const _)))

theorem layerL (p : Op M) (i u d : N M) (B : Real M) (l : lo u ≤ d) :
    Local d (Layer p i u d B) := by
  rintro x y h ⟨v,t⟩
  exact ⟨v.transfer (h.mono l),by rwa [← cyl_eq h]⟩

theorem layer_iff (p : Op M) (i u d w : N M) (B : Real M) (l : lo u ≤ d) :
    Child p i u d w (graph B) ↔ slice (Layer p i u d B) d w := by
  constructor
  · rintro ⟨⟨r,rfl⟩,c,h⟩
    have v := (sample_mem _).same (own r d)
    rw [Cyl,lo_tab] at v
    exact ⟨r,rfl,c.transfer (v.mono l),h⟩
  rintro ⟨r,rfl,v,h⟩
  exact ⟨⟨r,rfl⟩,v.transfer ((agreeCyl (sample_mem _)).mono l),h⟩

theorem layer_count (p : Op M) (i u d : N M) (B : Real M) (l : lo u ≤ d) :
    tally (fun w => Child p i u d w (graph B)) (S (lastWord d)) =
      size (Layer p i u d B) d := by
  simp only [layer_iff p i u d _ B l]
  have c := tally_card (slice_local (layerR p i u d B) d) (S (lastWord d))
  have e : (fun w => slice (Layer p i u d B) d w ∧ w < S (lastWord d)) =
      slice (Layer p i u d B) d := by
    apply funext; intro w; apply propext
    refine ⟨And.left,fun h => ⟨h,ltS.mpr (level_le _ _ ?_)⟩⟩
    exact ⟨_,h.choose_spec.1⟩
  rw [e] at c
  exact c.value.symm

end CohenWords.Internal
