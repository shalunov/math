import IU4102CrossRows
import IU4102MoveSlots
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W i j k p m n b d x y z f g σ τ q p₀ p₁ q₀ q₁ r s m' n' b' d' : V}
variable {mult mult₀ mult₁ local₀ local₁ : Prop}

private theorem classSet (H : ZF V) (labels : ClassLabels w a L W i p mult) (b : V) :
    internal (fun x => val p x b) := by
  obtain ⟨B,read⟩ := sep H w (fun x => val p x b) (valF 1 0 2) (push p fun _ => b)
    (by intro; simp only [valS,push])
  exact ⟨B,fun x => (read x).trans (and_iff_right_of_imp fun h => (typed labels.labels h).1)⟩

private theorem classEmb (H : ZF V) (labels : ClassLabels w a L W i p mult)
    (nd : val p n d) (b : V) :
    emb (fun x => val p x b) (fun x => val p x d) := by
  have dom := classSet H labels b
  by_cases h : mult
  · obtain ⟨u,gu,iu⟩ := labels.many h d (typed labels.labels nd).2
    obtain ⟨f,gf,rd⟩ := restrictGraph (D := fun x => val p x d) H gu dom
      (fun _ e => (typed labels.labels e).1) (fun _ _ _ xy => (typed gu xy).2)
    exact ⟨f,gf,fun x y z xz yz => iu x y z ((rd x z).mp xz).2 ((rd y z).mp yz).2⟩
  obtain ⟨u,gu,rd⟩ := constantGraph (B := fun x => val p x d) H dom nd
  exact ⟨u,gu,fun x y z xz yz => labels.unique h x y b ((rd x z).mp xz).1 ((rd y z).mp yz).1⟩

private theorem classBij (H : ZF V) (labels : ClassLabels w a L W i p mult)
    (mb : val p m b) (nd : val p n d) :
    ∃ f, ModelBijection (fun x => val p x b) (fun y => val p y d) f := by
  obtain ⟨f,gf,fi⟩ := classEmb H labels nd b
  obtain ⟨g,gg,gi⟩ := classEmb H labels mb d
  obtain ⟨B,hB⟩ := classSet H labels b
  obtain ⟨D,hD⟩ := classSet H labels d
  have eb : (fun x => val p x b) = el B := funext fun x => propext (hB x).symm
  have ed : (fun y => val p y d) = el D := funext fun y => propext (hD y).symm
  rw [eb,ed] at gf gg ⊢
  obtain ⟨t,gt,ti,to',_⟩ := internalBernstein H gf gi gg fi
  exact ⟨t,gt,ti,to'⟩

/-- A bijection of two classes with one pair prescribed. -/
theorem ClassLabels.pointed (H : ZF V) (labels : ClassLabels w a L W i p mult)
    (mb : val p m b) (nd : val p n d) :
    ∃ g, ModelBijection (fun x => val p x b) (fun y => val p y d) g ∧ val g m n := by
  obtain ⟨f,bj⟩ := classBij H labels mb nd
  obtain ⟨r,mr⟩ := total bj.graph mb
  have rd := (typed bj.graph mr).2
  obtain ⟨σ,per,read⟩ := exchange H (typed labels.labels rd).1 (typed labels.labels nd).1
  have img {x y : V} (xd : val p x d) (xy : val σ x y) : val p y d := by
    rcases ((read x y).mp xy).2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩
    · exact nd
    · exact rd
    exact xd
  have gf : graph f (fun x => val p x b) (el w) := retype bj.graph
    (fun _ _ xy => (typed labels.labels (typed bj.graph xy).2).1)
  obtain ⟨g,gg,eq⟩ := chain H gf per.1
  refine ⟨g,⟨retype gg ?_,?_,?_⟩,(eq m n).mpr ⟨r,mr,(read r n).mpr
    ⟨(typed labels.labels rd).1,.inl ⟨rfl,rfl⟩⟩⟩⟩
  · intro x y xy
    obtain ⟨z,xz,zy⟩ := (eq x y).mp xy
    exact img (typed bj.graph xz).2 zy
  · intro x y z xz yz
    obtain ⟨l,xl,lz⟩ := (eq x z).mp xz
    obtain ⟨t,yt,tz⟩ := (eq y z).mp yz
    cases per.2.1 l t z lz tz
    exact bj.inj x y l xl yt
  intro y yd
  obtain ⟨x,xy⟩ := per.2.2 y (typed labels.labels yd).1
  have yx := (read y x).mpr ⟨(typed labels.labels yd).1,((read x y).mp xy).2.rev⟩
  obtain ⟨l,lx⟩ := bj.onto x (img yd yx)
  exact ⟨l,(eq l y).mpr ⟨x,lx,xy⟩⟩

#print axioms ClassLabels.pointed

end IU4102.Native
