import IU4102JointRevision
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}



def MiddleRead (w Y Y' i j t c S U d h g a : V) : Prop :=
  (∀ r v, r ∈ d → val h r v → ¬ Incident c r → (LinkBit Y' i t r ↔ void v)) ∧
  (∀ r, r ∈ w → Incident c r → (LinkBit Y' i t r ↔ LinkBit Y i t r)) ∧
  (j ∈ a → MarkedUp Y' j t S U d g)

theorem Respects.incident (old : Respects k U U (SharedIndex c c)) (xy : rel U k x y) :
    Incident c x ↔ Incident c y := by
  constructor
  · rintro ⟨l,lx⟩
    obtain ⟨b,by',_⟩ := (old _ _ _ _ xy xy).mp ⟨l,lx,lx⟩
    exact ⟨b,by'⟩
  rintro ⟨b,by'⟩
  obtain ⟨l,lx,_⟩ := (old _ _ _ _ xy xy).mpr ⟨b,by',by'⟩
  exact ⟨l,lx⟩

theorem MiddleExtension.change (H : ZF V) (trees : AddressTrees w a L W)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (cls : ClassLabels w a L W i p₀ True)
    (old : DiagramMove w a L W U D Y) (marks : MarkBank w a L W S)
    (common : Respects k U U (SharedIndex c₀ c₀))
    (test : MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D)
    (tw : t ∈ w) (free : ¬ MarkedTarget S U i t)
    (bw : b ∈ w) (dw : d ∈ w) (gh : maps h w w) (gg : maps g w w) :
    ∃ U' m l n, Revision w a L W i S U U' ∧ HoldsClass i p₀ U U' ∧ rel U' i m t ∧
      m ∉ b ∧ l ∉ b ∧ n ∉ b ∧ val p₁ m l ∧ MemberPair p₃ p₁ q₃ q₁ n m ∧
      ∀ Y', DiagramMove w a L W U' D Y' → MiddleRead w Y Y' i j t c₀ S U d h g a := by
  have hw := trees.nats
  have ka := trees.height.1 i ia k (succMem ki)
  obtain ⟨x,xt⟩ := old.per.ontoAt ia tw
  obtain ⟨s,xs⟩ := total cls.labels (old.per.types xt).2.1
  obtain ⟨r,rw,bnd⟩ := marks.2
  obtain ⟨B,bw',bb,rb⟩ := jointLength H hw bw rw
  obtain ⟨c,u,v,cw,gu,gv,pull,up'⟩ := old.per.neighbors H hw k j dw gh gg
  obtain ⟨m,l,n,mw,_,_,mb,lb,nb,sm,ms,ml,nm,down,up,shared⟩ :=
    test s B c u v (typed cls.labels xs).2 bw' cw gu gv
  have sib := sm.symm.trans (cls.parent _ _ xs).symm
  obtain ⟨U',rev,mt,hold⟩ := old.per.reassignMember H trees marks.1 xt mw sib cls ms xs
    (fun sr => mb (rb _ (bnd i m sr))) (fun sx => free ⟨x,sx,xt⟩)
  refine ⟨U',m,l,n,rev,hold,mt,fun h' => mb (bb _ h'),fun h' => lb (bb _ h'),
    fun h' => nb (bb _ h'),ml,nm,?_⟩
  intro Y' new'
  have same := rev.before k (succMem ki)
  refine ⟨?_,?_,fun ja => up'.upper H new' (up ja) ij mt rev.keep⟩
  · intro r' y rd ry missing
    obtain ⟨z,zr⟩ := old.per.ontoAt ka ((omegaOrd H hw).1 d dw r' rd)
    obtain ⟨zc,zy⟩ := pull _ _ _ zr rd ry
    exact (new'.link H ki mt ((same _ _).mp zr)).symm.trans
      (down z y zc zy (fun inc => missing ((common.incident zr).mp inc)))
  intro r' rw' inc
  obtain ⟨z,zr⟩ := old.per.ontoAt ka rw'
  exact (new'.link H ki mt ((same _ _).mp zr)).symm.trans
    ((shared _ _ xs ((common.incident zr).mpr inc)).trans (old.link H ki xt zr))

end IU4102.Native
