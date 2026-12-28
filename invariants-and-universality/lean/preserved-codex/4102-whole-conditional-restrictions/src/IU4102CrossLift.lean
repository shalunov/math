import IU4102CrossRow
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W k U U' σ τ ρ b d c c' p p' : V}
variable {priv many : Prop} {shared : Bool}

/-- View both kinds of labels as partial functions from a slot to its
label. Shared labels are stored in the reverse direction. -/
private def Tag (shared : Bool) (c x m : V) : Prop :=
  if shared then val c m x else val c x m

private def tagF (shared : Bool) (c x m : Nat) : F :=
  if shared then valF c m x else valF c x m

private theorem tagS (s : Nat → V) (shared : Bool) (c x m : Nat) :
    sat (tagF shared c x m) s ↔ Tag shared (s c) (s x) (s m) := by
  cases shared <;> simp only [tagF,Tag,valS,ite_true,Bool.false_eq_true,ite_false]

private structure Tags (w a L W k c : V) (shared : Bool) (priv many : Prop) : Prop where
  typedAt : ∀ x m, Tag shared c x m → x ∈ w ∧ m ∈ w ∧ Siblings w a L W k x m
  single : ∀ x m n, Tag shared c x m → Tag shared c x n → m = n
  cover : ∀ m, m ∈ w → ∃ x, Tag shared c x m
  limited : ¬ priv → ∀ x, x ∈ w → ∃ m, Tag shared c x m
  spare : priv → ∀ x, x ∈ w →
    emb (el w) (fun y => InFibre w a L W k x y ∧ ¬ ∃ m, Tag shared c y m)
  unique : ¬ many → ∀ x y m, Tag shared c x m → Tag shared c y m → x = y
  abundant : many → ∀ m, m ∈ w → emb (el w) (fun x => Tag shared c x m)

private theorem SharedLabels.tags (labels : SharedLabels w a L W k c priv) :
    Tags w a L W k c true priv False :=
  ⟨fun _ _ mx => ⟨(typed labels.labels mx).2,(typed labels.labels mx).1,
    (labels.parent _ _ mx).symm⟩,fun x m n mx nx => labels.single m n x mx nx,
    fun _ mw => total labels.labels mw,labels.limited,labels.other,
    fun _ _ _ _ mx my => IU4103.unique labels.labels mx my,fun bad => bad.elim⟩

private theorem ClassLabels.tags (labels : ClassLabels w a L W k c many) :
    Tags w a L W k c false False many :=
  ⟨fun _ _ xm => ⟨(typed labels.labels xm).1,(typed labels.labels xm).2,
    labels.parent _ _ xm⟩,fun _ _ _ xm xn => IU4103.unique labels.labels xm xn,
    labels.covers,fun _ _ xw => total labels.labels xw,fun bad => bad.elim,
    labels.unique,labels.many⟩

private def TagEdge (shared : Bool) (w a L W U k b c c' ρ x y : V) : Prop :=
  (∀ h, rel U k x h → Siblings w a L W k h y) ∧
  (¬ (x ∈ b ∧ y ∈ b)) ∧
  ∀ m n, val ρ m n → (Tag shared c x m ↔ Tag shared c' y n)

private theorem Tags.room (H : ZF V) (trees : AddressTrees w a L W)
    (act : TreeAction w a L W U) (ka : k ∈ a)
    (src : Tags w a L W k c shared priv many) (tgt : Tags w a L W k c' shared priv many)
    (bw : b ∈ w) (codes : CrossRow w a L W U k d ρ)
    (lo : ∀ x m, x ∈ b → Tag shared c x m → m ∈ d)
    (hi : ∀ y n, y ∈ b → Tag shared c' y n → n ∈ d) :
    RoomForRows w (TagEdge shared w a L W U k b c c' ρ) := by
  have hw := trees.nats
  intro x xw
  by_cases has : ∃ m, Tag shared c x m
  · obtain ⟨m,xm⟩ := has
    obtain ⟨_,mw,sib⟩ := src.typedAt _ _ xm
    obtain ⟨n,mn⟩ := total codes.per.1 mw
    have nw := (typed codes.per.1 mn).2
    have edge (y : V) (yn : Tag shared c' y n) : TagEdge shared w a L W U k b c c' ρ x y := by
      refine ⟨?_,fun bad => codes.far _ _ mn (lo x m bad.1 xm) (hi y n bad.2 yn),?_⟩
      · intro h xh
        obtain ⟨t,mt⟩ := act.defined ka mw
        exact ((act.siblingsIff H trees xh mt).mp sib).trans
          ((codes.sib _ _ _ mn mt).trans (tgt.typedAt y n yn).2.2.symm)
      intro r s rs
      constructor
      · intro xr
        cases src.single _ _ _ xm xr
        exact IU4103.unique codes.per.1 mn rs ▸ yn
      intro ys
      cases tgt.single _ _ _ yn ys
      exact codes.per.2.1 _ _ _ mn rs ▸ xm
    by_cases mult : many
    · right
      intro h hw'
      obtain ⟨y,yw,yh,yn⟩ := aboveFinite H hw (fun _ e => (tgt.typedAt _ _ e).1)
        (tgt.abundant mult n nw) hw'
      exact ⟨y,yw,yh,edge y yn⟩
    obtain ⟨y,yn⟩ := tgt.cover n nw
    exact .inl ⟨y,(tgt.typedAt y n yn).1,edge y yn,fun r _ ry =>
      src.unique mult r x m ((ry.2.2 m n mn).mpr yn) xm⟩
  right
  intro h hw'
  have private' : priv := Classical.byContradiction fun no => has (src.limited no x xw)
  obtain ⟨s,xs⟩ := act.defined ka xw
  obtain ⟨l,lw,hl,bl⟩ := jointLength H hw hw' bw
  obtain ⟨y,yw,yl,⟨_,sy⟩,none'⟩ := aboveFinite H hw (fun _ e => e.1.1)
    (tgt.spare private' s (act.types xs).2.2) lw
  exact ⟨y,yw,fun yh => yl (hl _ yh),fun _ xr => act.single xs xr ▸ sy,
    fun bad => yl (bl _ bad.2),fun m n _ =>
      iff_of_false (fun xm => has ⟨m,xm⟩) (fun yn => none' ⟨n,yn⟩)⟩

private theorem Tags.lift (H : ZF V) (trees : AddressTrees w a L W)
    (act : TreeAction w a L W U) (ka : k ∈ a)
    (src : Tags w a L W k c shared priv many) (tgt : Tags w a L W k c' shared priv many)
    (bw : b ∈ w) (codes : CrossRow w a L W U k d ρ)
    (lo : ∀ x m, x ∈ b → Tag shared c x m → m ∈ d)
    (hi : ∀ y n, y ∈ b → Tag shared c' y n → n ∈ d) :
    ∃ σ, CrossRow w a L W U k b σ ∧
      ∀ x y m n, val σ x y → val ρ m n → (Tag shared c x m ↔ Tag shared c' y n) := by
  obtain ⟨U',rev,inv⟩ := act.inverse H
  obtain ⟨τ,back,rt⟩ := codes.inverse H trees act ka inv
  have flip {x y : V} (xw : x ∈ w) (yw : y ∈ w) :
      TagEdge shared w a L W U' k b c' c τ y x ↔ TagEdge shared w a L W U k b c c' ρ x y := by
    obtain ⟨h,xh⟩ := act.defined ka xw
    obtain ⟨t,yt⟩ := rev.defined ka yw
    have eq := act.siblingsIff H trees xh ((inv _ _ _).mp yt)
    constructor
    · rintro ⟨sib,far,ok⟩
      refine ⟨?_,fun bad => far bad.symm,fun m n mn => (ok _ _ ((rt n m).mpr mn)).symm⟩
      intro l xl
      exact act.single xh xl ▸ eq.mp (sib _ yt).symm
    rintro ⟨sib,far,ok⟩
    refine ⟨?_,fun bad => far bad.symm,fun n m nm => (ok _ _ ((rt n m).mp nm)).symm⟩
    intro l yl
    exact rev.single yt yl ▸ (eq.mpr (sib _ xh)).symm
  have backwards : RoomForRows w (fun y x => TagEdge shared w a L W U k b c c' ρ x y) := by
    intro y yw
    rcases tgt.room H trees rev ka src bw back hi lo y yw with ⟨x,xw,yx,only⟩|large
    · exact .inl ⟨x,xw,(flip xw yw).mp yx,fun z zw xz => only z zw ((flip xw zw).mpr xz)⟩
    right
    intro l lw
    obtain ⟨x,xw,xl,yx⟩ := large l lw
    exact ⟨x,xw,xl,(flip xw yw).mp yx⟩
  obtain ⟨σ,per,step⟩ := matchRows H trees.nats (TagEdge shared w a L W U k b c c' ρ)
    (both (.all (.imp (relF 5 6 3 0) (siblingsF 4 7 8 9 6 0 1)))
      (both (.imp (both (.mem 2 9) (.mem 0 9)) .bot)
        (.all (.all (.imp (valF 12 1 0) (iffF (tagF shared 13 4 1) (tagF shared 14 2 0)))))))
    (push U (push k (push a (push L (push W (push b (push ρ (push c fun _ => c'))))))))
    (by intros; simp only [TagEdge,andS,sat,relS,siblingsS,Not,iffS,tagS,valS,push])
    (src.room H trees act ka tgt bw codes lo hi) backwards
  exact ⟨σ,⟨per,fun _ _ h xy => (step _ _ xy).1 h,
    fun _ _ xy xb yb => (step _ _ xy).2.1 ⟨xb,yb⟩⟩,fun _ _ m n xy => (step _ _ xy).2.2 m n⟩

theorem SharedLabels.crossLift (H : ZF V) (trees : AddressTrees w a L W)
    (act : TreeAction w a L W U) (ka : k ∈ a)
    (src : SharedLabels w a L W k c priv) (tgt : SharedLabels w a L W k c' priv)
    (bw : b ∈ w) (codes : CrossRow w a L W U k d ρ)
    (lo : ∀ m x, val c m x → x ∈ b → m ∈ d)
    (hi : ∀ n y, val c' n y → y ∈ b → n ∈ d) :
    ∃ σ, CrossRow w a L W U k b σ ∧ CrossSharedCodes c c' σ ρ :=
  src.tags.lift H trees act ka tgt.tags bw codes (fun x m xb mx => lo m x mx xb)
    (fun y n yb ny => hi n y ny yb)

theorem ClassLabels.crossLift (H : ZF V) (trees : AddressTrees w a L W)
    (act : TreeAction w a L W U) (ka : k ∈ a)
    (src : ClassLabels w a L W k p many) (tgt : ClassLabels w a L W k p' many)
    (bw : b ∈ w) (codes : CrossRow w a L W U k d ρ)
    (lo : ∀ x m, x ∈ b → val p x m → m ∈ d)
    (hi : ∀ y n, y ∈ b → val p' y n → n ∈ d) :
    ∃ σ, CrossRow w a L W U k b σ ∧ CrossClassCodes p p' σ ρ :=
  src.tags.lift H trees act ka tgt.tags bw codes lo hi

#print axioms SharedLabels.crossLift
#print axioms ClassLabels.crossLift
end IU4102.Native
