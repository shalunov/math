import TreeSplice
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension SyntaxAll
namespace Construction
variable {φ₀ ψ₀ : Formula} {Ω o h M T' D' A' : V.obj}

theorem run (V : ZFCModel.{0}) (φ : Formula) (j : Describes Graph ψ₀) :
    ∃ T D, Run V φ ψ₀ V.omegaTwo V.omega V.empty V.omegaTwo T D := by
  let Ω := V.omegaTwo
  let e := push Ω (push V.omega (V.env V.empty))
  have o : V.Ordinal Ω := V.laws.omegaTwo_spec.1.1
  apply assemble o
  obtain ⟨X,m⟩ := V.cut Ω e (fun s => ¬ ∃ T D, Block V φ ψ₀ (s 1) (s 2) (s 3) (s 0) T D)
    (by repeat first | apply dBlock | apply D.neg | apply D.some)
  change ∀ a, V.mem a X ↔ V.mem a Ω ∧ ¬ ∃ T D, Block V φ ψ₀ Ω V.omega V.empty a T D at m
  intro a h
  by_contra b
  obtain ⟨x,d,k⟩ := V.laws.foundation X (nonempty_set ((m _).mpr ⟨h,b⟩))
  obtain ⟨l,n⟩ := (m _).mp d
  have r (y) (hy : V.mem y x) : ∃ T D, Block V φ ψ₀ Ω V.omega V.empty y T D :=
    Classical.byContradiction fun z => k _ hy ((m _).mpr ⟨o.1 _ l _ hy,z⟩)
  obtain ⟨_,_,s⟩ := assemble (ord_mem o l) r
  exact n (add_cell j (ord_mem o l) s)

theorem on_final :
    On V V.omegaTwo V.omega V.omegaTwo T p ↔
      graphCS V p ∧ ∀ x v, V.atPair p x v → allows V T p x v := by
  constructor
  · rintro ⟨u,i,c,_,f⟩
    refine ⟨⟨u,i,c⟩,?_⟩
    intro x v d
    obtain ⟨r,h,m⟩ := f _ _ d
    exact ⟨_,_,h,rfl,m⟩
  rintro ⟨⟨u,i,c⟩,f⟩
  refine ⟨u,i,c,?_,?_⟩
  · obtain ⟨_,l,_,r⟩ := c
    exact fun _ h => l _ (r _ h)
  intro x v d
  obtain ⟨_,_,h,rfl,m⟩ := f _ _ d
  exact ⟨_,h,m⟩

theorem restricted_site (s : Site V V.omegaTwo V.omega V.omegaTwo T D₀ P L)
    (t : Site V V.omegaTwo V.omega a T D₀ Q E) (h : V.mem a V.omegaTwo) :
    Cut V P a Q := by
  intro p
  rw [t.1,s.1]
  exact ⟨fun i => ⟨⟨i.1,i.2.1,i.2.2.1,
    fun _ l => V.laws.omegaTwo_spec.1.1.1 _ h _ (i.2.2.2.1 _ l),i.2.2.2.2⟩,i.2.2.2.1⟩,
    fun ⟨i,k⟩ => ⟨i.1,i.2.1,i.2.2.1,k,i.2.2.2.2⟩⟩

theorem make_iteration (j : Describes Graph ψ₀)
    (f : Run V φ₀ ψ₀ V.omegaTwo V.omega V.empty V.omegaTwo T D₀)
    (s : Site V V.omegaTwo V.omega V.omegaTwo T D₀ P L) : Iteration V P L T D₀ := by
  have h := site_order j V.laws.omegaTwo_spec.1.1 f s
  refine ⟨fun _ => (s.1 _).trans on_final,s.2.2,fun x y z _ _ _ => h.2.2 x y z,?_⟩
  intro x v r u hx hr hu er eu k m
  obtain ⟨Q,E,t,l⟩ := cell_rules j (f _ hx)
  have c := restricted_site s t hx
  have i := (c _).mpr ⟨hr,er⟩
  have d := (c _).mpr ⟨hu,eu⟩
  exact l.1 _ _ _ i d ((t.2.2 _ _ d i).mpr ((s.2.2 _ _ hu hr).mp k)) m

theorem iteration (V : ZFCModel.{0}) :
    ∃ φ ψ P L T D, Describes Condition φ ∧ Describes Graph ψ ∧
      Run V φ ψ V.omegaTwo V.omega V.empty V.omegaTwo T D ∧
      Site V V.omegaTwo V.omega V.omegaTwo T D P L ∧ Iteration V P L T D := by
  obtain ⟨φ,i⟩ := codes Condition conditionF
  obtain ⟨ψ,j⟩ := codes Graph graphF
  obtain ⟨T,D,f⟩ := run V φ j
  obtain ⟨P,L,s⟩ := site V V.omegaTwo V.omega V.omegaTwo T D
  exact ⟨_,_,_,_,_,_,i,j,f,s,make_iteration j f s⟩
end Construction

end IU13B2.Dyadic.InternalTree
