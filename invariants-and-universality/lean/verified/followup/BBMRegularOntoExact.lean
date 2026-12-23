module
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Ordinal.Family

/-!
Narrow-import replay of the BBM.onto section, shalunov/math
bing-bledsoe-mauldin/BBM/General.lean, blob 5780123bed1acadac09574265c370150163aed6a.
-/
@[expose] public section
noncomputable section

namespace BBM
open Cardinal Order Set
open scoped Cardinal Ordinal

section
variable {A : Type} [ConditionallyCompleteLinearOrderBot A] [WellFoundedLT A] [NoMaxOrder A]

private def accFrom (B : Set A) : Set A :=
  {x | ∀ y < x, ∃ b ∈ B, y ≤ b ∧ b < x}

omit [WellFoundedLT A] in
private theorem club_accFrom (hu : ℵ₀ < cof A) {B : Set A} (hc : IsCofinal B) :
    IsClub (accFrom B) := by
  constructor
  · intro S hS _ _ x hx y hy
    obtain ⟨z,hz,hyz,hzx⟩ := hx.exists_between hy
    obtain ⟨b,hb,hyb,hbz⟩ := hS hz y hyz
    exact ⟨b,hb,hyb,hbz.trans_le hzx⟩
  · intro a
    have next (x : A) : ∃ b ∈ B, x < b := by
      obtain ⟨y,hy⟩ := exists_gt x
      obtain ⟨b,hb,hyb⟩ := hc y
      exact ⟨b,hb,hy.trans_le hyb⟩
    choose f hf hg using next
    let g : ℕ → A := Nat.rec a fun _ x => f x
    have bound : BddAbove (range g) := by
      refine .of_not_isCofinal fun h => (cof_le h).not_gt (mk_range_le.trans_lt ?_)
      simpa using hu
    have step (n : ℕ) : g n < g (n + 1) := hg (g n)
    refine ⟨sSup (range g), ?_, le_csSup bound ⟨0,rfl⟩⟩
    intro y hy
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := (lt_csSup_iff bound (range_nonempty g)).mp hy
    exact ⟨g (n+1),hf (g n),(hn.trans (step n)).le,
      lt_csSup_of_lt bound ⟨n+1+1,rfl⟩ (step (n+1))⟩

omit [NoMaxOrder A] in
private theorem increasingSeq (θ : Cardinal) (S : Set A) (hs : θ ≤ #S) :
    ∃ g : θ.ord.ToType → A, StrictMono g ∧ ∀ t, g t ∈ S := by
  have h : typeLT θ.ord.ToType ≤ typeLT S := by
    rw [Ordinal.type_toType, Cardinal.ord_le, Ordinal.card_type]
    exact hs
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp h
  exact ⟨fun i => (e i).val,fun _ _ hij => e.map_rel_iff.mpr hij,fun i => (e i).property⟩

omit [NoMaxOrder A] in
private theorem intervals (θ : Cardinal) (hθ : θ.IsRegular) (S : Set A) :
    ∃ f : A → θ.ord.ToType, θ ≤ #S →
      ∀ B : Set A, S ⊆ accFrom B → ∀ t, ∃ b ∈ B, f b = t := by
  classical
  have : Nonempty θ.ord.ToType := nonempty_ord_toType hθ.ne_zero
  have : NoMaxOrder θ.ord.ToType := Cardinal.noMaxOrder hθ.aleph0_le
  let o := Classical.arbitrary θ.ord.ToType
  by_cases hs : θ ≤ #S
  · obtain ⟨g,hg,hgS⟩ := increasingSeq θ S hs
    let P (b : A) (t : θ.ord.ToType) := g t ≤ b ∧ ∀ u, t < u → b < g u
    let f (b : A) := if h : ∃ t, P b t then h.choose else o
    refine ⟨f,fun _ B hB t => ?_⟩
    obtain ⟨u,htu,humin⟩ := wellFounded_lt.has_min (Ioi t) (exists_gt t)
    obtain ⟨b,hb,hlo,hhi⟩ := hB (hgS u) _ (hg htu)
    have p : P b t := by
      refine ⟨hlo,fun v htv => ?_⟩
      exact hhi.trans_le (hg.monotone (le_of_not_gt (humin v htv)))
    have ex : ∃ v, P b v := ⟨t,p⟩
    refine ⟨b,hb,?_⟩
    dsimp only [f]
    rw [dite_eq_left ex]
    exact le_antisymm (le_of_not_gt fun h => (p.2 _ h).not_ge ex.choose_spec.1)
      (le_of_not_gt fun h => (ex.choose_spec.2 _ h).not_ge p.1)
  · exact ⟨fun _ => o,fun h => (hs h).elim⟩

private def floorOn (D : Set A) (a : A) := sSup (D ∩ Iic a)

omit [WellFoundedLT A] [NoMaxOrder A] in
private theorem floorOn_le (D : Set A) (a : A) : floorOn D a ≤ a :=
  csSup_le' fun _ h => h.2

omit [WellFoundedLT A] [NoMaxOrder A] in
private theorem le_floorOn {D : Set A} {x a : A} (hx : x ∈ D) (hle : x ≤ a) :
    x ≤ floorOn D a :=
  le_csSup ⟨a,fun _ h => h.2⟩ ⟨hx,hle⟩

private def ladderShape (T : Type) [LinearOrder T] (x : A) (g : T → A) : Prop :=
  StrictMono g ∧ (∀ t, g t < x) ∧ ∀ a < x, ∃ t, a < g t

omit [NoMaxOrder A] in
private theorem ladderIndex (θ : Cardinal) (hθ : θ.IsRegular) (ht : θ < cof A)
    (D : Set A) (hD : IsCofinal D) :
    ∃ x : A, ∃ e : θ.ord.ToType → A, ladderShape θ.ord.ToType x e ∧ ∀ t, e t ∈ D := by
  have : Nonempty θ.ord.ToType := nonempty_ord_toType hθ.ne_zero
  have : NoMaxOrder θ.ord.ToType := Cardinal.noMaxOrder hθ.aleph0_le
  obtain ⟨e,he,hD'⟩ := increasingSeq θ D (ht.le.trans (cof_le hD))
  have bound : BddAbove (range e) := by
    apply BddAbove.of_not_isCofinal
    exact fun h => (cof_le h).not_gt (mk_range_le.trans_lt (by rwa [mk_ord_toType]))
  refine ⟨sSup (range e), e, ⟨he,?_,?_⟩,hD'⟩
  · intro t
    obtain ⟨u,hu⟩ := exists_gt t
    exact lt_csSup_of_lt bound ⟨u,rfl⟩ (he hu)
  · intro a ha
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := (lt_csSup_iff bound (range_nonempty e)).mp ha
    exact ⟨t,ht⟩

omit [WellFoundedLT A] [NoMaxOrder A] in
private theorem floorSize {θ : Cardinal} (hθ : θ.IsRegular)
    {x : A} {e g : θ.ord.ToType → A} (he : ladderShape θ.ord.ToType x e)
    (hg : ladderShape θ.ord.ToType x g) (D : Set A) (hd : ∀ t, e t ∈ D) :
    θ ≤ #(range (floorOn D ∘ g)) := by
  let S := range (floorOn D ∘ g)
  have low (a : S) : a.val < x := by
    obtain ⟨v,⟨t,rfl⟩⟩ := a
    exact (floorOn_le D (g t)).trans_lt (hg.2.1 t)
  choose f hf using fun a : S => he.2.2 _ (low a)
  have co : IsCofinal (range f) := by
    intro t
    obtain ⟨u,hu⟩ := hg.2.2 (e t) (he.2.1 t)
    let a : S := ⟨floorOn D (g u),u,rfl⟩
    refine ⟨f a,⟨a,rfl⟩,?_⟩
    exact (he.1.lt_iff_lt.mp ((le_floorOn (hd t) hu.le).trans_lt (hf a))).le
  have hh := (cof_le co).trans mk_range_le
  rwa [Ordinal.cof_toType,hθ.cof_ord] at hh

omit [WellFoundedLT A] [NoMaxOrder A] in
private theorem refineSequence (I : Type) [LinearOrder I] [WellFoundedLT I]
    (E : Set A → Set A) (botE : ∀ D, (⊥ : A) ∈ E D) :
    ∃ D : I → Set A, (∀ i, (⊥ : A) ∈ D i) ∧
      (∀ ⦃i j⦄, i < j → D j ⊆ D i ∧ D j ⊆ E (D i)) ∧
      ∀ i, (⋂ k, E (D k)) ⊆ D i := by
  let F (i : I) (r : ∀ j, j < i → Set A) : Set A := {x | ∀ j, ∀ h : j < i, x ∈ E (r j h)}
  let D : I → Set A := wellFounded_lt.fix (C := fun _ => Set A) F
  have eq (i : I) (x : A) : x ∈ D i ↔ ∀ j, j < i → x ∈ E (D j) := by
    unfold D
    rw [WellFounded.fix_eq]
    rfl
  refine ⟨D,fun i => (eq i _).mpr fun _ _ => botE _,?_,?_⟩
  · intro i j hij
    exact ⟨fun x hx => (eq i x).mpr fun k hk => (eq j x).mp hx k (hk.trans hij),
      fun x hx => (eq j x).mp hx i hij⟩
  · exact fun i x hx => (eq i x).mpr fun j _ => mem_iInter.mp hx j

private theorem cofinalOfMk {κ : Cardinal} {S : Set κ.ord.ToType} (hs : #S = κ) :
    IsCofinal S := by
  by_contra hn
  obtain ⟨y,hy⟩ := not_isCofinal_iff.mp hn
  have sub : S ⊆ Iio y := fun _ h => hy _ h
  have lt := mk_Iio_lt y (by rw [mk_ord_toType, Ordinal.type_toType])
  rw [mk_ord_toType] at lt
  exact ((mk_le_mk_of_subset sub).trans_lt lt).ne hs

omit [NoMaxOrder A] in
private theorem guess (θ : Cardinal) (hθ : θ.IsRegular) (hlt : succ θ < cof A)
    (E : Set A → Set A) (botE : ∀ D, (⊥ : A) ∈ E D) (clubE : ∀ D, IsClub (E D))
    (L : A → θ.ord.ToType → A)
    (hL : ∀ x, (∃ g, ladderShape θ.ord.ToType x g) → ladderShape θ.ord.ToType x (L x)) :
    ∃ (D : Set A) (x : A), θ ≤ #(range (floorOn D ∘ L x)) ∧ range (floorOn D ∘ L x) ⊆ E D := by
  classical
  let I := (succ θ).ord.ToType
  have hr := isRegular_succ hθ.aleph0_le
  have : Nonempty I := nonempty_ord_toType hr.ne_zero
  have : NoMaxOrder I := Cardinal.noMaxOrder hr.aleph0_le
  obtain ⟨D,botD,sub,hD⟩ := refineSequence I E botE
  have hω := hr.aleph0_le.trans_lt hlt
  have club : IsClub (⋂ i, E (D i)) := IsClub.iInter hω.ne'
    (by simpa only [I,lift_id,mk_ord_toType] using hlt) (fun i => clubE _)
  obtain ⟨x,e,he,heD⟩ := ladderIndex θ hθ ((lt_succ θ).trans hlt) _ club.isCofinal
  by_contra hn
  have miss (i : I) : ∃ t, floorOn (D i) (L x t) ∉ E (D i) := by
    by_contra bad
    apply hn
    refine ⟨D i,x,floorSize hθ he (hL x ⟨e,he⟩) (D i) (fun t => hD i (heD t)),?_⟩
    rintro _ ⟨t,rfl⟩
    exact by_contradiction fun h => bad ⟨t,h⟩
  choose t ht using miss
  obtain ⟨u,hu⟩ := Cardinal.infinite_pigeonhole t
    (by simpa only [I,mk_ord_toType] using hr.aleph0_le)
    (by simpa only [I,mk_ord_toType,hr.cof_ord] using lt_succ θ)
  have hc : IsCofinal (t ⁻¹' {u}) := cofinalOfMk (hu.trans (mk_ord_toType _))
  let v (i : I) := floorOn (D i) (L x u)
  obtain ⟨_,⟨i,hi,rfl⟩,hmin⟩ := wellFounded_lt.has_min (v '' (t ⁻¹' {u})) (hc.nonempty.image v)
  obtain ⟨k,hk⟩ := exists_gt i
  obtain ⟨j,hj,hkj⟩ := hc k
  have hij := hk.trans_le hkj
  have hvj : v j ≤ v i := csSup_le' (fun z hz => le_floorOn ((sub hij).1 hz.1) hz.2)
  have heq := hvj.antisymm (le_of_not_gt (hmin (v j) ⟨j,hj,rfl⟩))
  have hev : v j ∈ E (D i) := (clubE _).csSup_mem (t := D j ∩ Iic (L x u))
    (fun z hz => (sub hij).2 hz.1) ⟨⊥,botD j,bot_le⟩ ⟨L x u,fun _ hz => hz.2⟩
  change t i = u at hi
  have bad := ht i
  rw [hi] at bad
  rw [heq] at hev
  exact bad hev

private theorem ontoGeneric (θ : Cardinal) (hθ : θ.IsRegular) (hlt : succ θ < cof A) :
    ∃ f : A → A → θ.ord.ToType,
      ∀ B : Set A, IsCofinal B → ∃ i, ∀ t, ∃ b ∈ B, f i b = t := by
  classical
  have ladders (x : A) : ∃ g, (∃ h, ladderShape θ.ord.ToType x h) →
      ladderShape θ.ord.ToType x g := by
    by_cases h : ∃ g, ladderShape θ.ord.ToType x g
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨fun _ => x,fun e => (h e).elim⟩
  choose L hL using ladders
  choose f hf using fun (D : Set A) (x : A) => intervals θ hθ (range (floorOn D ∘ L x))
  by_contra hn
  have bad (D : Set A) : ∃ B : Set A, IsCofinal B ∧ ¬∃ i, ∀ t, ∃ b ∈ B, f D i b = t := by
    by_contra h
    apply hn
    refine ⟨f D,fun B hB => ?_⟩
    exact by_contradiction fun x => h ⟨B,hB,x⟩
  choose B hc hb using bad
  let E (D : Set A) := accFrom (B D)
  have hω := (isRegular_succ hθ.aleph0_le).aleph0_le.trans_lt hlt
  obtain ⟨D,x,hs,he⟩ := guess θ hθ hlt E
    (fun _ _ hy => (not_lt_of_ge bot_le hy).elim)
    (fun D => club_accFrom hω (hc D)) L hL
  exact hb D ⟨x,hf D x hs (B D) he⟩

end

theorem onto (κ θ : Cardinal.{0}) (hκ : κ.IsRegular) (hθ : θ.IsRegular)
    (hlt : Order.succ θ < κ) :
    ∃ f : κ.ord.ToType → κ.ord.ToType → θ.ord.ToType,
      ∀ B : Set κ.ord.ToType, Cardinal.mk B = κ → ∃ i, ∀ t, ∃ b ∈ B, f i b = t := by
  have : Nonempty κ.ord.ToType := nonempty_ord_toType hκ.ne_zero
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
  obtain ⟨f,hf⟩ := ontoGeneric (A := κ.ord.ToType) θ hθ (by
    rw [Ordinal.cof_toType,hκ.cof_ord]
    exact hlt)
  exact ⟨f,fun B hB => hf B (cofinalOfMk hB)⟩

end BBM

end
#print axioms BBM.onto
