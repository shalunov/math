import IU4102SwapClassSpec
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W i j k p m n b d x y z f g σ τ q p₀ p₁ q₀ q₁ r s m' n' b' d' : V}
variable {mult mult₀ mult₁ local₀ local₁ : Prop}

private def Turn (p f b d x y : V) : Prop :=
  val f x y ∨ val f y x ∨ (¬ val p x b ∧ ¬ val p x d ∧ x = y)

private theorem Turn.rev (edge : Turn p f b d x y) : Turn p f b d y x := by
  rcases edge with xy|yx|⟨xb,xd,rfl⟩
  · exact .inr (.inl xy)
  · exact .inl yx
  exact .inr (.inr ⟨xb,xd,rfl⟩)

private theorem Turn.fn (labels : ClassLabels w a L W i p mult)
    (bij : ModelBijection (fun x => val p x b) (fun x => val p x d) f)
    (ne : b ≠ d) (left : Turn p f b d x y) (right : Turn p f b d x z) : y = z := by
  have dis {x y z : V} (xy : val f x y) (zx : val f z x) :=
    ne (IU4103.unique labels.labels (typed bij.graph xy).1 (typed bij.graph zx).2)
  rcases left with xy|yx|⟨nb,nd,rfl⟩ <;> rcases right with xz|zx|⟨nb',nd',rfl⟩
  · exact unique bij.graph xy xz
  · exact (dis xy zx).elim
  · exact (nb' (typed bij.graph xy).1).elim
  · exact (dis xz yx).elim
  · exact bij.inj _ _ _ yx zx
  · exact (nd' (typed bij.graph yx).2).elim
  · exact (nb (typed bij.graph xz).1).elim
  · exact (nd (typed bij.graph zx).2).elim
  rfl

private theorem turnPermutation (H : ZF V) (labels : ClassLabels w a L W i p mult)
    (bij : ModelBijection (fun x => val p x b) (fun x => val p x d) f) (ne : b ≠ d) :
    ∃ σ, SlotPermutation w σ ∧ (∀ x y, val σ x y → val σ y x) ∧
      ∀ x y, val σ x y ↔ x ∈ w ∧ Turn p f b d x y := by
  have step (x : V) (xw : x ∈ w) : ∃ y, y ∈ w ∧ Turn p f b d x y := by
    by_cases xb : val p x b
    · obtain ⟨y,xy⟩ := total bij.graph xb
      exact ⟨y,(typed labels.labels (typed bij.graph xy).2).1,.inl xy⟩
    by_cases xd : val p x d
    · obtain ⟨y,yx⟩ := bij.onto x xd
      exact ⟨y,(typed labels.labels (typed bij.graph yx).1).1,.inr (.inl yx)⟩
    exact ⟨x,xw,.inr (.inr ⟨xb,xd,rfl⟩)⟩
  obtain ⟨σ,gs,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (Turn p f b d) (alt (valF 2 1 0) (alt (valF 2 0 1)
      (both (.imp (valF 3 1 4) .bot) (both (.imp (valF 3 1 5) .bot) (.eq 1 0)))))
    (push f (push p (push b fun _ => d)))
    (by intros; simp only [Turn,orS,andS,sat,valS,Not,push]) (by
      intro x xw
      obtain ⟨y,yw,edge⟩ := step x xw
      exact ⟨y,yw,fun z => ⟨fun h => h.fn labels bij ne edge,fun eq => eq.symm ▸ edge⟩⟩)
  have rev (x y : V) (xy : val σ x y) : val σ y x :=
    (read y x).mpr ⟨(typed gs xy).2,((read x y).mp xy).2.rev⟩
  exact ⟨σ,⟨gs,fun _ _ _ xz yz => unique gs (rev _ _ xz) (rev _ _ yz),fun x xw => by
    obtain ⟨y,xy⟩ := total gs xw
    exact ⟨y,rev _ _ xy⟩⟩,rev,read⟩

/-- Swap two whole classes in a parent fibre, with the image of one
member prescribed. This applies unchanged to the extra-row labels. -/
theorem ClassLabels.swapClass (H : ZF V) (_hw : omega w)
    (labels : ClassLabels w a L W i p mult) (mb : val p m b) (nd : val p n d)
    (sib : Siblings w a L W i b d) : ∃ σ, ClassSwap w a L W i p m n b d σ := by
  have mw := (typed labels.labels mb).1
  by_cases eq : b = d
  · subst d
    obtain ⟨σ,perm,read⟩ := exchange H mw (typed labels.labels nd).1
    have mn := (labels.parent _ _ mb).trans (labels.parent _ _ nd).symm
    refine ⟨σ,labels.labels,perm,?_,(read m n).mpr ⟨mw,.inl ⟨rfl,rfl⟩⟩,
      fun x y xy => (read y x).mpr ⟨(typed perm.1 xy).2,((read x y).mp xy).2.rev⟩,
      ?_,fun _ x y xy => ((read x y).mp xy).2,?_⟩
    · intro x y xy
      rcases ((read x y).mp xy).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,rfl⟩
      · exact mn
      · exact mn.symm
      exact Siblings.refl
    · intro x y xy no _
      rcases ((read x y).mp xy).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,rfl⟩
      · exact (no mb).elim
      · exact (no nd).elim
      rfl
    intro x y r s xy xr ys
    have rs : r = s := by
      rcases ((read x y).mp xy).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,rfl⟩
      · exact (IU4103.unique labels.labels xr mb).trans (IU4103.unique labels.labels nd ys)
      · exact (IU4103.unique labels.labels xr nd).trans (IU4103.unique labels.labels mb ys)
      exact IU4103.unique labels.labels xr ys
    cases rs
    exact Exchange.equalLabel _ _
  obtain ⟨f,bj,forced⟩ := labels.pointed H mb nd
  obtain ⟨σ,perm,rev,read⟩ := turnPermutation H labels bj eq
  have par {x y : V} (xy : val f x y) : Siblings w a L W i x y :=
    (labels.parent _ _ (typed bj.graph xy).1).trans
      (sib.trans (labels.parent _ _ (typed bj.graph xy).2).symm)
  refine ⟨σ,labels.labels,perm,?_,(read m n).mpr ⟨mw,.inl forced⟩,rev,?_,fun e => (eq e).elim,?_⟩
  · intro x y xy
    rcases ((read x y).mp xy).2 with h|h|⟨_,_,rfl⟩
    · exact par h
    · exact (par h).symm
    exact Siblings.refl
  · intro x y xy nb nd'
    rcases ((read x y).mp xy).2 with h|h|⟨_,_,rfl⟩
    · exact (nb (typed bj.graph h).1).elim
    · exact (nd' (typed bj.graph h).2).elim
    rfl
  intro x y r s xy xr ys
  rcases ((read x y).mp xy).2 with h|h|⟨nb,nd',rfl⟩
  · exact .inl ⟨IU4103.unique labels.labels xr (typed bj.graph h).1,
      IU4103.unique labels.labels ys (typed bj.graph h).2⟩
  · exact .inr (.inl ⟨IU4103.unique labels.labels xr (typed bj.graph h).2,
      IU4103.unique labels.labels ys (typed bj.graph h).1⟩)
  exact .inr (.inr ⟨fun e => nb (e ▸ xr),fun e => nd' (e ▸ xr),IU4103.unique labels.labels ys xr⟩)

#print axioms ClassLabels.swapClass

end IU4102.Native
