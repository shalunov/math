import IU4102FibreAbundance
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}

/-- An injection from shared labels to slots. Omitted slots are the private part. -/
structure SharedLabels (w a L W i f : V) (hasPrivate : Prop) : Prop where
  labels : maps f w w
  single : inj f
  parent : ∀ k l, val f k l → Siblings w a L W i k l
  common : ∀ k, k ∈ w → emb (el w) (fun l => InFibre w a L W i k l ∧ ∃ m, val f m l)
  limited : ¬ hasPrivate → onto f (el w)
  other : hasPrivate → ∀ k, k ∈ w →
    emb (el w) (fun l => InFibre w a L W i k l ∧ ¬ ∃ m, val f m l)

/-- A member projects to its class, numbered inside its own parent fibre. -/
structure ClassLabels (w a L W i f : V) (multiple : Prop) : Prop where
  labels : maps f w w
  covers : onto f (el w)
  parent : ∀ k l, val f k l → Siblings w a L W i k l
  unique : ¬ multiple → inj f
  many : multiple → ∀ k, k ∈ w → emb (el w) (fun l => val f l k)

theorem RichRosters.index (H : ZF V) (s : RichRosters w a L W i π σ) (flag : Prop) :
    ∃ f g, SharedLabels w a L W i f flag ∧ ClassLabels w a L W i g flag := by
  have common (f : V) (gf : maps f w w) (inf : inj f)
      (par : ∀ k l, val f k l → Siblings w a L W i k l) (k : V) (kw : k ∈ w) :
      emb (el w) (fun l => InFibre w a L W i k l ∧ ∃ m, val f m l) := by
    apply compose H (s.all k kw)
    obtain ⟨D,dom⟩ := sep H w (Siblings w a L W i k)
      (siblingsF 1 2 3 4 5 6 0) (push w (push a (push L (push W (push i (fun _ => k))))))
      (by intro; simp only [siblingsS,push])
    obtain ⟨r,gr,read⟩ := restrictGraph (C := InFibre w a L W i k)
      (D := fun l => InFibre w a L W i k l ∧ ∃ m, val f m l) H gf ⟨D,dom⟩
      (fun _ h' => h'.1) (fun m l km ml =>
        ⟨⟨(typed gf ml).2,km.2.trans (par m l ml)⟩,m,ml⟩)
    exact ⟨r,gr,fun b c e be ce => inf b c e ((read b e).mp be).2 ((read c e).mp ce).2⟩
  by_cases p : flag
  · exact ⟨σ,π,⟨s.mark,s.inject,s.markParent,common σ s.mark s.inject s.markParent,
      fun n => (n p).elim,fun _ => s.spare⟩,s.project,fun k kw => by
        obtain ⟨l,kl⟩ := total s.mark kw
        exact ⟨l,s.sectionAt k l kl⟩,s.projectParent,fun n => (n p).elim,fun _ => s.many⟩
  obtain ⟨f,gf,eq⟩ := idGraph (A := el w) (B := el w) H ⟨w,fun _ => Iff.rfl⟩ (fun _ h' => h')
  have injf : inj f := fun k l m km lm => ((eq k m).mp km).2.symm.trans ((eq l m).mp lm).2
  have par (k l : V) (kl : val f k l) : Siblings w a L W i k l :=
    ((eq k l).mp kl).2.symm ▸ Siblings.refl
  have onf : onto f (el w) := fun k kw => ⟨k,(eq k k).mpr ⟨kw,rfl⟩⟩
  exact ⟨f,f,⟨gf,injf,par,common f gf injf par,fun _ => onf,fun h' => (p h').elim⟩,
    gf,onf,par,fun _ => injf,fun h' => (p h').elim⟩

/-- k, i and j are the split rank and its first two successors. The
higher constraints only read existing ranks of a diagram. -/
structure PairSide (w a L W k i j c p q e : V) (priv localOnly : Prop) : Prop where
  common : SharedLabels w a L W k c priv
  classes : ClassLabels w a L W i p priv
  sharedClasses : SharedLabels w a L W i q localOnly
  extra : ClassLabels w a L W j e (¬ priv ∧ localOnly)

theorem AddressTrees.pairSide (H : ZF V) (trees : AddressTrees w a L W)
    (ad : AD w) (k i j : V) (priv localOnly : Prop) :
    ∃ c p q e, PairSide w a L W k i j c p q e priv localOnly := by
  obtain ⟨_,_,hk⟩ := trees.richRosters H ad k
  obtain ⟨_,_,hi⟩ := trees.richRosters H ad i
  obtain ⟨_,_,hj⟩ := trees.richRosters H ad j
  obtain ⟨c,_,hc,_⟩ := hk.index H priv
  obtain ⟨_,p,_,hp⟩ := hi.index H priv
  obtain ⟨q,_,hq,_⟩ := hi.index H localOnly
  obtain ⟨_,e,_,he⟩ := hj.index H (¬ priv ∧ localOnly)
  exact ⟨c,p,q,e,hc,hp,hq,he⟩


end IU4102.Native
